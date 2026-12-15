import Conjectures.Cuts.Refuteb00060f70a9973a6abaef17e.Geometry567

section
/- Real Fourier energy bound and edge density for the circle graph, Liu §2.1. -/
namespace PL567.Seed
open Finset
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {t : ℕ}

theorem has_character (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ ψ : AddChar K ℝ, ψ.IsPrimitive := by
  let _ := ZMod.algebra K 2
  exact ⟨_,AddChar.isPrimitive_traceChar (F:=K) (IsPrimitiveRoot.neg_one (R:=ℝ) 0 (by decide))⟩

variable (ψ : AddChar K ℝ)
def wave (A : Finset K) (a : K) : ℝ := ∑ x ∈ A, ψ (a*x)

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma wave_square (A : Finset K) (a : K) :
    wave ψ A a ^ 2 = ∑ u ∈ A ×ˢ A, ψ (a*(u.1 + u.2)) := by
  simp only [wave,sq,sum_mul_sum,sum_product,mul_add,AddChar.map_add_eq_mul]

lemma parseval (hp : ψ.IsPrimitive) {ι : Type} (A : Finset ι) (f : ι → K) :
    ∑ a : K, (∑ x ∈ A, ψ (a*f x)) ^ 2 =
      Fintype.card K * ∑ x ∈ A, ((A.filter fun y => f x=f y).card : ℝ) := by
  simp_rw [sq,sum_mul_sum,← AddChar.map_add_eq_mul,← mul_add]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [fun y => AddChar.sum_mulShift (f x+f y) hp, CharTwo.add_eq_zero, Nat.cast_ite, Nat.cast_zero]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

lemma waves (hp : ψ.IsPrimitive) (A : Finset K) :
    ∑ a, wave ψ A a ^ 2 = (Fintype.card K : ℝ) * A.card := by
  unfold wave
  rw [parseval ψ hp A (fun y=>y)]
  have he : ∀ x ∈ A, A.filter (fun y => x = y) = {x} := by
    intro x hx
    ext y; simp [eq_comm];rintro rfl;exact hx
  congr 1
  calc
    _ = ∑ _x ∈ A, (1:ℝ) := sum_congr rfl fun x hx => by rw [he x hx];simp
    _ = _ := by simp

lemma energy (htwo : ∃ j : ℕ, t=2^j) :
    let S := circle K t
    let A := S ×ˢ S
    ∑ x ∈ A, ((A.filter fun y => x.1 + x.2 = y.1 + y.2).card : ℝ) ≤ 3 * (S.card:ℝ)^2 := by
  intro S A
  have he : (A.filter fun x => x.1=x.2).card ≤ S.card := by
    refine card_le_card_of_injOn Prod.fst (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1) ?_
    intro x hx y hy eq
    exact Prod.ext eq ((mem_filter.mp hx).2.symm.trans (eq.trans (mem_filter.mp hy).2))
  have hq : ∀ x ∈ A, ((A.filter fun y => x.1+x.2=y.1+y.2).card : ℝ)
        ≤ (if x.1=x.2 then (S.card:ℝ) else 0) + 2 := by
    intro x hx
    by_cases h : x.1=x.2
    · rw [ite_eq_left h]
      simp only [h, CharTwo.add_self_eq_zero, show ∀ a : K, 0 = a ↔ a = 0 from fun _ => eq_comm, CharTwo.add_eq_zero]
      exact le_trans (Nat.cast_le.mpr he) (le_add_of_nonneg_right (by norm_num))
    · rw [ite_eq_right h,zero_add]
      have hs : (A.filter fun y => x.1+x.2=y.1+y.2) ⊆ {x, x.swap} := by
        intro y hy
        obtain ⟨hx1,hx2⟩ := mem_product.mp hx
        obtain ⟨hy',eq⟩ := mem_filter.mp hy
        obtain ⟨hy1,hy2⟩ := mem_product.mp hy'
        rcases sidon htwo hx1 hx2 hy1 hy2 h eq with ⟨a,b⟩ | ⟨a,b⟩
        · exact mem_insert.mpr (Or.inl (Prod.ext a.symm b.symm))
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext b.symm a.symm)))
      have h2 : ({x,x.swap} : Finset (K×K)).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      exact_mod_cast (card_le_card hs).trans h2
  apply (sum_le_sum hq).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hc : A.card=S.card*S.card := card_product _ _
  rw [hc,Nat.cast_mul]
  nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he)
    (Nat.cast_nonneg (α:=ℝ) S.card)]

lemma moment (hp : ψ.IsPrimitive) (htwo : ∃ j : ℕ, t=2^j) :
    ∑ a : K, wave ψ (circle K t) a ^ 4 ≤
      Fintype.card K * (3 * ((circle K t).card:ℝ)^2) := by
  simp_rw [show (4:ℕ)=2*2 by rfl, pow_mul, wave_square]
  rw [parseval ψ hp _ (fun x : K × K => x.1+x.2)]
  exact mul_le_mul_of_nonneg_left (energy htwo) (by positivity)

omit [CharP K 2] in
lemma wave_rotate {h : K} (hh : h ∈ circle K t) (a : K) :
    wave ψ (circle K t) (a*h) = wave ψ (circle K t) a := by
  refine sum_bij (fun x _ => h*x) ?_ ?_ ?_ (fun x _ => by rw [mul_assoc])
  · intro x hx
    rw [mem_circle,mul_pow,mem_circle.mp hh,mem_circle.mp hx,one_mul]
  · intro x _ y _
    exact mul_left_cancel₀ (ne_zero hh)
  · intro x hx
    refine ⟨x/h, ?_,mul_div_cancel₀ x (ne_zero hh)⟩
    rw [mem_circle,div_pow,mem_circle.mp hx,mem_circle.mp hh,div_one]

lemma wave_lower (hp : ψ.IsPrimitive) (htwo : ∃ j : ℕ, t=2^j) (ht : 64 ≤ t)
    (hc : Fintype.card K=t^24) {a : K} (ha : a ≠ 0) :
    -(2 * (t : ℝ)^9) ≤ wave ψ (circle K t) a := by
  let S := circle K t
  have he : (S.card:ℝ) * wave ψ S a ^ 4 ≤ ∑ b : K, wave ψ S b ^ 4 := by
    calc
      _ = ∑ _h ∈ S, wave ψ S a ^ 4 := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ b ∈ S.image (a*·), wave ψ S b ^ 4 := by
        rw [sum_image (fun _ _ _ _ => mul_left_cancel₀ ha)]
        exact sum_congr rfl fun h hh => by rw [show wave ψ S (a*h)=wave ψ S a from wave_rotate ψ hh a]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => by positivity)
  have hm := he.trans (moment ψ hp htwo)
  have hc' : S.card=t^12+1 := card_circle ht hc
  change (S.card:ℝ) * wave ψ S a ^ 4 ≤ Fintype.card K * (3 * (S.card : ℝ)^2) at hm
  have hpos : (0:ℝ) < S.card := by rw [hc'];positivity
  have hw : wave ψ S a ^ 4 ≤ 3 * (S.card : ℝ) * Fintype.card K := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hm]
  rw [hc', hc, Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_pow] at hw
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have hu : (t:ℝ)^24 ≤ (t:ℝ)^36 := pow_le_pow_right₀ ht' (by decide)
  by_contra! h
  change wave ψ S a < -(2 * (t:ℝ)^9) at h
  have hh := pow_lt_pow_left₀ (show 2 * (t:ℝ)^9 < -wave ψ S a by linarith) (by positivity) (by decide : 4 ≠ 0)
  linarith only [hw,hu,hh,show 0 ≤ (t:ℝ)^24 by positivity]

def spanPairs (S A : Finset K) : Finset (K × K) :=
  (A ×ˢ A).filter fun u => u.1+u.2 ∈ S

lemma spectral (hp : ψ.IsPrimitive) (S A : Finset K) :
    ∑ a : K, wave ψ S a * wave ψ A a ^ 2 =
      (Fintype.card K : ℝ) * (spanPairs S A).card := by
  simp_rw [wave_square,mul_sum, wave, sum_mul]
  rw [sum_comm]
  unfold spanPairs
  have he : ∀ u : K × K, (∑ a : K, ∑ h ∈ S, ψ (a*h) * ψ (a*(u.1+u.2))) =
        if u.1+u.2 ∈ S then (Fintype.card K:ℝ) else 0 := by
    intro u
    rw [sum_comm]
    simp_rw [← AddChar.map_add_eq_mul,← mul_add, fun h => AddChar.sum_mulShift (h+(u.1+u.2)) hp,
      Nat.cast_ite,Nat.cast_zero,CharTwo.add_eq_zero]
    rw [sum_ite_eq']
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem span_lower (htwo : ∃ j : ℕ, t=2^j) (ht : 64 ≤ t)
    (hc : Fintype.card K=t^24) (A : Finset K) (hA : 10*t^22 ≤ A.card) :
    80*t^32 ≤ (spanPairs (circle K t) A).card := by
  obtain ⟨φ,hφ⟩ := has_character K
  let S := circle K t
  have m : ∀ a : K, (if a=0 then (S.card : ℝ)*A.card^2 else 0) ≤
      wave φ S a * wave φ A a ^ 2 + (2*(t:ℝ)^9)*wave φ A a ^ 2 := by
    intro a
    by_cases ha : a=0
    · subst a
      have h0 : ∀ X : Finset K, wave φ X 0 = X.card := by simp [wave]
      rw [h0,h0,ite_eq_left rfl]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right ha,← add_mul]
      exact mul_nonneg (neg_le_iff_add_nonneg.mp (wave_lower φ hφ htwo ht hc ha)) (sq_nonneg _)
  have hm := sum_le_sum (s:=univ) (fun a _ => m a)
  rw [sum_ite_eq',ite_eq_left (mem_univ _),sum_add_distrib,spectral φ hφ,
    ← mul_sum,waves φ hφ,show S.card=t^12+1 from card_circle ht hc,hc] at hm
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hm
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ha : 10*(t:ℝ)^22 ≤ A.card := by exact_mod_cast hA
  have hb : 8*(t:ℝ)^34 ≤ (t:ℝ)^12*A.card - 2*(t:ℝ)^33 := by
    linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ (t:ℝ)^12 by positivity),
      pow_le_pow_right₀ ht' (by decide : 33 ≤ 34)]
  have hh := mul_le_mul hb ha (by positivity) (by linarith only [hb,show 0 ≤ (t:ℝ)^34 by positivity])
  have hpos : 0 < (t:ℝ)^24 := by positivity
  have he : 80*(t:ℝ)^32 ≤ (spanPairs S A).card := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    linarith only [hm,hh,sq_nonneg (A.card:ℝ)]
  exact_mod_cast he
end
end PL567.Seed
end

section
/- An independent-thinning lemma with square constraints, after Liu §2.1.
   Unlike deleting the surviving squares, we directly condition them away.
   Positive correlation also preserves the lower bound on the probability of small degrees. -/

namespace PL567.Seed
open Finset
open scoped Classical
noncomputable section
variable {K E : Type} [Fintype K] [Fintype E] [DecidableEq E] {t : ℕ}

omit [Fintype E] in
lemma pr_many {p : E → ℝ} (hp : Valid p) {ι : Type} (U : Finset ι)
    (A : ι → Finset E → Prop) (B : Finset E → Prop) (s : Finset E) {d : ℝ}
    (h : ∀ u ∈ U, pr s p (A u) ≤ d)
    (hb : ∀ z ⊆ s, B z → ∃ u ∈ U, A u z) :
    pr s p B ≤ U.card * d := by
  calc
    _ ≤ ∑ u ∈ U, pr s p (A u) := by
      unfold pr avg
      rw [sum_comm (s:=U)]
      refine sum_le_sum fun z hz => ?_
      have nn : ∀ u ∈ U, 0 ≤ weight s p z * (if A u z then (1:ℝ) else 0) := by
        intro u _
        split <;> simp [weight_nn hp]
      dsimp only
      split
      · next hB =>
          obtain ⟨u,hu,hz'⟩ := hb z (mem_powerset.mp hz) hB
          simpa only [ite_eq_left hz'] using single_le_sum nn hu
      · rw [mul_zero]
        exact sum_nonneg nn
    _ ≤ ∑ _u ∈ U, d := sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma degree_bound (ht : 64 ≤ t) :
    (t : ℝ)^24 * Real.exp (-(t:ℝ)^10/2) ≤ 1/2 := by
  rw [neg_div, Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have he : (t:ℝ)^10 / 6 ≤ Real.exp ((t:ℝ)^10 / 6) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have he' := pow_le_pow_left₀ (by positivity) he 3
  rw [← Real.exp_nat_mul,show (↑(3:ℕ):ℝ)*((t:ℝ)^10/6)=(t:ℝ)^10/2 by norm_num; ring] at he'
  have hl : (432:ℝ) ≤ (t:ℝ)^6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht' 6)
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (t:ℝ)^24 by positivity),he']

lemma two_pow_le (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) n
  rw [← Real.exp_nat_mul,mul_one] at h
  exact h

lemma sparse_bound (ht : 64 ≤ t) :
    (2:ℝ)^(t^24) * Real.exp (-5*(t:ℝ)^24) * Real.exp (8*(t:ℝ)^16) < 1/2 := by
  have he : (2:ℝ)^(t^24) ≤ Real.exp ((t:ℝ)^24) := by
    rw [← Nat.cast_pow]
    exact two_pow_le _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add]
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have hu : (64:ℝ) ≤ (t:ℝ)^8 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht' 8)
  have hq : (1:ℝ) ≤ (t:ℝ)^16 := one_le_pow₀ (by linarith)
  have hs : (t:ℝ)^24 + -5*(t:ℝ)^24 + 8*(t:ℝ)^16 ≤ -1 := by
    linarith only [hq,mul_le_mul_of_nonneg_right hu (show 0 ≤ (t:ℝ)^16 by positivity)]
  refine (Real.exp_le_exp.mpr hs).trans_lt ?_
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith only [Real.exp_one_gt_d9])

set_option maxHeartbeats 800000 in
lemma thin (ht : 64 ≤ t) (hc : Fintype.card K=t^24)
    (star : K → Finset E) (span : Finset K → Finset E) (bad : Finset (Finset E))
    (hstar : ∀ x, (star x).card ≤ t^12+1)
    (hspan : ∀ A : Finset K, 10*t^22 ≤ A.card → 40*t^32 ≤ (span A).card)
    (hbad : ∀ b ∈ bad, b.card=4) (hsmall : bad.card ≤ 4*t^48) :
    ∃ z : Finset E, avoid bad z ∧ (∀ x, (z ∩ star x).card ≤ t^10) ∧
      ∀ A : Finset K, 10*t^22 ≤ A.card → (z ∩ span A).Nonempty := by
  let p : E → ℝ := fun _ => 1/(t:ℝ)^8
  let s : Finset E := univ
  let D : Finset E → Prop := fun z => ∀ x, (z ∩ star x).card ≤ t^10
  let A : Finset E → Prop := fun z => ∀ U : Finset K, 10*t^22 ≤ U.card → (z ∩ span U).Nonempty
  have h64 : (64:ℝ) ≤ t := by exact_mod_cast ht
  have h1 : (1:ℝ) ≤ t := by linarith
  have hpos : (0:ℝ) < t := by linarith
  have hp : Valid p := fun i => ⟨by unfold p; positivity,
    (div_le_one (by positivity)).mpr (one_le_pow₀ h1)⟩
  have hmean : ∀ I : Finset E, ∑ i ∈ I, p i = (I.card:ℝ)/(t:ℝ)^8 := by
    intro I
    simp [p,div_eq_mul_inv]
  have hd : 1/2 ≤ pr s p D := by
    have hD : pr s p (fun z => ¬ D z) ≤ 1/2 := by
      have hc' : ((univ : Finset K).card:ℝ) = (t:ℝ)^24 := by simp [hc]
      refine le_trans (pr_many (d:=Real.exp (-(t:ℝ)^10/2)) hp univ
        (fun x z => (t:ℝ)^10 ≤ ((z ∩ star x).card:ℝ)) _ _ ?_ ?_) ?_
      · intro x _
        apply pr_upper hp (subset_univ _)
        rw [hmean,← mul_div_assoc,div_le_iff₀ (by positivity)]
        have hu : ((star x).card:ℝ) ≤ (t:ℝ)^12+1 := by exact_mod_cast hstar x
        have hv : (8:ℝ) ≤ (t:ℝ)^6 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h64 6)
        linarith only [hu,mul_le_mul_of_nonneg_right hv (show 0 ≤ (t:ℝ)^12 by positivity),
          one_le_pow₀ (n:=12) h1]
      · intro z _ h
        unfold D at h
        push Not at h
        obtain ⟨x,hx⟩ := h
        exact ⟨x,mem_univ _,by exact_mod_cast hx.le⟩
      · rw [hc']; exact degree_bound ht
    linarith only [hD,pr_add_not s p D]
  have hA : pr s p (fun z => ¬ A z) ≤ (2:ℝ)^(t^24) * Real.exp (-5*(t:ℝ)^24) := by
    have hc' : ((univ : Finset K).powerset.card:ℝ) = (2:ℝ)^(t^24) := by simp [hc]
    rw [← hc']
    refine pr_many hp univ.powerset
      (fun U z => 10*t^22 ≤ U.card ∧ ¬ (z ∩ span U).Nonempty) _ _ ?_ ?_
    · intro U _
      by_cases hu : 10*t^22 ≤ U.card
      · have hs : (40:ℝ)*(t:ℝ)^24 ≤ ∑ i ∈ span U, p i := by
          rw [hmean,le_div_iff₀ (by positivity)]
          have hu' : (40:ℝ)*(t:ℝ)^32 ≤ (span U).card := by exact_mod_cast hspan U hu
          linarith only [hu']
        refine le_trans (pr_mono hp ?_) ((pr_lower hp (show span U ⊆ s from subset_univ _)).trans
          (Real.exp_le_exp.mpr (by linarith only [hs])))
        intro z _ h
        rw [not_nonempty_iff_eq_empty.mp h.2,card_empty,Nat.cast_zero]
        linarith only [hs, show 0 < (t:ℝ)^24 by positivity]
      · simp only [hu,false_and,pr,avg,ite_false,mul_zero,sum_const_zero]
        exact (Real.exp_pos _).le
    · intro z _ h
      unfold A at h
      push Not at h
      obtain ⟨U,hU,hz⟩ := h
      exact ⟨U,mem_powerset.mpr (subset_univ _),hU,not_nonempty_iff_eq_empty.mpr hz⟩
  have hcost : ∀ b ∈ bad, cost s p b = 1/(t:ℝ)^32 := by
    intro b hb
    rw [cost_prod (show b ⊆ s from subset_univ _) p]
    simp only [p,prod_const,hbad b hb,div_pow,one_pow,← pow_mul]
  have hsm : ∀ b ∈ bad, cost s p b ≤ 1/2 := by
    intro b hb
    rw [hcost b hb]
    exact one_div_le_one_div_of_le (by norm_num)
      (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h64 32))
  have hsum : 2 * ∑ b ∈ bad, cost s p b ≤ 8*(t:ℝ)^16 := by
    rw [sum_congr rfl hcost,sum_const,nsmul_eq_mul,← mul_assoc,← mul_div_assoc,mul_one]
    rw [div_le_iff₀ (by positivity)]
    have hs : (bad.card:ℝ) ≤ 4*(t:ℝ)^48 := by exact_mod_cast hsmall
    linarith only [hs]
  have hdown : Antitone D := fun _ _ hz hd x =>
    (card_le_card (inter_subset_inter hz (Subset.refl _))).trans (hd x)
  by_contra! hf
  have hu : pr s p (fun z => D z ∧ avoid bad z) ≤ pr s p (fun z => ¬A z) := by
    refine pr_mono hp ?_
    intro z _ h hz
    obtain ⟨U,htU,hU⟩ := hf z h.2 h.1
    exact not_nonempty_iff_eq_empty.mpr hU (hz U htU)
  have he := hd.trans (pr_avoid_protect hp hsm hdown)
  have hq := mul_le_mul (Real.exp_le_exp.mpr hsum) (hu.trans hA)
    (pr_nn hp _ _) (Real.exp_pos _).le
  rw [mul_comm (Real.exp (8 * (t:ℝ)^16))] at hq
  exact (not_le.mpr (sparse_bound ht)) (he.trans hq)
end
end PL567.Seed
end

section
/- Peilin Liu §2.1: directions with triangle- and square-free sparse subgraph.
   We obtain the needed exponents directly by conditioning, without deleting edges. -/
namespace PL567.Seed
open Finset
noncomputable section
variable {K : Type} [Field K] [DecidableEq K]

def orbit (S : Finset K) (x : K) : Finset (Sym2 K) := S.image fun h => s(x,x+h)

def span (S A : Finset K) : Finset (Sym2 K) :=
  (spanPairs S A).image fun u => s(u.1,u.2)

def frame (x y z w : K) : Finset (Sym2 K) :=
  {s(x,y),s(y,z),s(z,w),s(w,x)}

omit [Field K] in
lemma four_frame {x y z w : K} (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) : (frame x y z w).card = 4 := by
  have h1 : s(x,y) ∉ ({s(y,z),s(z,w),s(w,x)} : Finset (Sym2 K)) := by
    simp [xy,xz,xw,yw,xy.symm]
  have h2 : s(y,z) ∉ ({s(z,w),s(w,x)} : Finset (Sym2 K)) := by
    simp [yz,yw,xy.symm]
  have h3 : s(z,w) ∉ ({s(w,x)} : Finset (Sym2 K)) := by
    simp [zw,xz.symm]
  rw [frame,card_insert_of_notMem h1,card_insert_of_notMem h2,card_insert_of_notMem h3,card_singleton]

lemma span_size (S A : Finset K) : (spanPairs S A).card ≤ 2 * (span S A).card := by
  let f := fun u : K × K => s(u.1,u.2)
  rw [card_eq_sum_card_image f (spanPairs S A)]
  calc
    _ ≤ ∑ _b ∈ (spanPairs S A).image f, (2:ℕ) := by
      refine sum_le_sum fun b hb => ?_
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      have hs : ((spanPairs S A).filter fun u => f u=f v) ⊆ {v,v.swap} := by
        intro u hu
        rcases Sym2.eq_iff.mp (mem_filter.mp hu).2 with ⟨h,k⟩|⟨h,k⟩
        · exact mem_insert.mpr (Or.inl (Prod.ext h k))
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext h k)))
      exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm];rfl

variable [Fintype K] [CharP K 2] {t : ℕ}

def frames (S : Finset K) : Finset (Finset (Sym2 K)) :=
  ((univ ×ˢ (S ×ˢ S)).image (fun u : K × K × K =>
    frame u.1 (u.1+u.2.1) (u.1+u.2.1+u.2.2) (u.1+u.2.2))).filter (fun F => F.card=4)

omit [CharP K 2] in
lemma frames_size (ht : 64 ≤ t) (hc : Fintype.card K=t^24) :
    (frames (circle K t)).card ≤ 4*t^48 := by
  unfold frames
  apply (card_filter_le _ _).trans
  apply card_image_le.trans
  rw [card_product,card_product,card_univ,hc,card_circle ht hc]
  have h : t^12+1 ≤ 2*t^12 := by
    have hu := one_le_pow₀ (n:=12) (show 1 ≤ t by omega)
    omega
  calc
    _ ≤ t^24 * (2*t^12 * (2*t^12)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
    _ = _ := by ring

def cayley (t : ℕ) (e : Finset (Sym2 K)) : SimpleGraph K where
  Adj x y := x+y ∈ circle K t ∧ s(x,y) ∈ e
  symm := ⟨fun x y h => by rw [add_comm y x,Sym2.eq_swap (a:=y) (b:=x)]; exact h⟩
  loopless := ⟨fun x h => ne_zero h.1 (CharTwo.add_self_eq_zero x)⟩

lemma square (htwo : ∃ j : ℕ, t=2^j) {e : Finset (Sym2 K)}
    (hf : avoid (frames (circle K t)) e) {x y z w : K}
    (a : (cayley t e).Adj x y) (b : (cayley t e).Adj y z) (c : (cayley t e).Adj z w)
    (d : (cayley t e).Adj w x) : x=z ∨ y=w := by
  by_cases h : y=w
  · exact Or.inr h
  have hne : x+y ≠ x+w := fun he => h (add_left_cancel he)
  have he : (x+y)+(x+w)=(y+z)+(w+z) := by
    simp only [add_add_add_comm x y x w,add_add_add_comm y z w z,
      CharTwo.add_self_eq_zero,zero_add,add_zero]
  rcases sidon htwo a.1 d.symm.1 b.1 c.symm.1 hne he with ⟨q,_⟩|⟨q,_⟩
  · exact Or.inl (add_right_cancel (q.trans (add_comm y z)))
  by_cases hx : x=z
  · exact Or.inl hx
  have hy : x+(x+y)=y := by rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have hw : x+(x+w)=w := by rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  have hz : x+(x+y)+(x+w)=z := by
    rw [q,add_comm w z,add_left_comm x z w,add_assoc z,CharTwo.add_self_eq_zero,add_zero]
  have hm : frame x y z w ∈ frames (circle K t) := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(x,x+y,x+w),mem_product.mpr
      ⟨mem_univ _,mem_product.mpr ⟨a.1,d.symm.1⟩⟩,?_⟩,four_frame a.ne hx d.ne.symm b.ne h c.ne⟩
    change frame x (x+(x+y)) (x+(x+y)+(x+w)) (x+(x+w))=_
    rw [hz,hy,hw]
  exact False.elim (hf _ hm (by simpa only [frame,insert_subset_iff,singleton_subset_iff] using
    (show s(x,y) ∈ e ∧ s(y,z) ∈ e ∧ s(z,w) ∈ e ∧ s(w,x) ∈ e from ⟨a.2,b.2,c.2,d.2⟩)))

lemma bound_degree {e : Finset (Sym2 K)} {x : K}
    (hd : (e ∩ orbit (circle K t) x).card ≤ t^10)
    (A : Finset K) (hA : ∀ y ∈ A, (cayley t e).Adj x y) :
    A.card ≤ t^10 := by
  refine le_trans (card_le_card_of_injOn (fun y => s(x,y)) ?_ ?_) hd
  · intro y hy
    have h := hA y hy
    exact mem_inter.mpr ⟨h.2,mem_image.mpr ⟨x+y,h.1,by
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]⟩⟩
  · intro y _ z _ eq
    rcases Sym2.eq_iff.mp eq with a|a
    · exact a.2
    · exact a.2.trans a.1

theorem directions (t : ℕ) (ht : 64 ≤ t) (K : Type) [Field K] [Fintype K] [CharP K 2]
    [DecidableEq K] (hc : Fintype.card K = t^24) (htwo : ∃ j : ℕ, t = 2^j) :
    ∃ L : SimpleGraph K, (∀ ⦃x y⦄, L.Adj x y → (x+y)^(t^12+1) = 1) ∧
      (∀ ⦃x y z⦄, L.Adj x y → L.Adj y z → ¬L.Adj x z) ∧
      (∀ ⦃x y z w⦄, L.Adj x y → L.Adj y z → L.Adj z w → L.Adj w x → x = z ∨ y = w) ∧
      (∀ x, ∀ A : Finset K, (∀ y ∈ A, L.Adj x y) → A.card ≤ t^10) ∧
      PL567.Sparse L (11*t^22) := by
  let S := circle K t
  have hs : ∀ A : Finset K, 10*t^22 ≤ A.card → 40*t^32 ≤ (span S A).card := by
    intro A hA
    have he : 80*t^32 ≤ 2 * (span S A).card :=
      (span_lower htwo ht hc A hA).trans (span_size S A)
    omega
  have hd : ∀ x, (orbit S x).card ≤ t^12+1 :=
    fun _ => card_image_le.trans_eq (card_circle ht hc)
  obtain ⟨e,hf,hdeg,ha⟩ := thin ht hc (orbit S) (span S) (frames S) hd hs
    (fun _ hb => (mem_filter.mp hb).2) (frames_size ht hc)
  refine ⟨cayley t e,fun _ _ h => mem_circle.mp h.1,?_,fun _ _ _ _ => square htwo hf,
    fun x => bound_degree (hdeg x),?_⟩
  · intro x y z xy yz xz
    apply sum_not_mem htwo xy.1 yz.1
    rw [add_assoc,← add_assoc y,CharTwo.add_self_eq_zero,zero_add]
    exact xz.1
  · intro A hA
    obtain ⟨b,hb⟩ := ha A ((Nat.mul_le_mul_right _ (by decide : 10 ≤ 11)).trans hA)
    obtain ⟨he,hs⟩ := mem_inter.mp hb
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp hs
    obtain ⟨hp,h⟩ := mem_filter.mp hm
    exact ⟨x,(mem_product.mp hp).1,y,(mem_product.mp hp).2,h,he⟩
end
end PL567.Seed
end

section
/- Liu §2.2.  Swapping the two parts also swaps the last two outputs, so all
   incidence arguments can be stated for just one of the two orientations.
   I_h and P_h are used via their defining equations rather than as subspaces. -/

namespace PL567.Seed
open Finset
noncomputable section

structure Site (K : Type) where
  x : K
  z : K
  u : K
  p : K
  q : K
  r : K
deriving DecidableEq, Fintype

variable {K : Type} [Field K] {t : ℕ} {L : SimpleGraph K}
variable {A B C X Y : Site K} {a b c d e h g : K}

def lin (t : ℕ) (x a : K) : K := x * a ^ (t^12) + x^2*a

structure Across (t : ℕ) (A X : Site K) : Prop where
  u : A.u + X.u = lin t A.x X.z + lin t X.x A.z
  p : A.p + X.p = A.x*X.x + A.z*X.z
  q : A.q + X.r = A.x^2*X.x
  r : A.r + X.q = A.x*X.x^2

structure Step (t : ℕ) (L : SimpleGraph K) (A B : Site K) : Prop where
  adj : L.Adj A.x B.x
  z : A.z = B.z
  u : (A.x+B.x)^3 * (A.u+B.u)^(t^12) = A.u+B.u
  q : A.q+B.q = (A.x+B.x)*(A.p+B.p)
  r : (A.x+B.x)*(A.r+B.r) = (A.p+B.p)^2

structure Context (t : ℕ) (L : SimpleGraph K) [Fintype K] : Prop where
  big : 64 ≤ t
  two : ∃ j : ℕ, t=2^j
  size : Fintype.card K=t^24
  along : ∀ ⦃x y⦄, L.Adj x y → (x+y)^(t^12+1)=1
  tri : ∀ ⦃x y z⦄, L.Adj x y → L.Adj y z → ¬L.Adj x z
  square : ∀ ⦃x y z w⦄, L.Adj x y → L.Adj y z → L.Adj z w → L.Adj w x → x=z ∨ y=w
  deg : ∀ x, ∀ D : Finset K, (∀ y ∈ D, L.Adj x y) → D.card ≤ t^10
  sparse : PL567.Sparse L (11*t^22)

lemma Across.symm (a : Across t A X) : Across t X A :=
  ⟨by rw [add_comm,a.u,add_comm],by rw [add_comm,a.p,mul_comm A.x,mul_comm A.z],
    by rw [add_comm,a.r,mul_comm],by rw [add_comm,a.q,mul_comm]⟩

lemma Step.symm (a : Step t L A B) : Step t L B A :=
  ⟨a.adj.symm,a.z.symm,by rw [add_comm B.x,add_comm B.u,a.u],
    by rw [add_comm B.q,add_comm B.x,add_comm B.p,a.q],
    by rw [add_comm B.x,add_comm B.r,add_comm B.p,a.r]⟩

lemma Site.ext' (x : A.x=B.x) (z : A.z=B.z) (u : A.u=B.u) (p : A.p=B.p)
    (q : A.q=B.q) (r : A.r=B.r) : A=B := by
  cases A;cases B;simp_all

def other (t : ℕ) (A : Site K) (x z : K) : Site K :=
  ⟨x,z, lin t x A.z + lin t A.x z - A.u, x*A.x + z*A.z - A.p,
    x^2*A.x - A.r,x*A.x^2 - A.q⟩

lemma other_across (t : ℕ) (A : Site K) (x z : K) :
    Across t (other t A x z) A := by constructor <;> simp [other]

lemma Across.eq_other (a : Across t X A) : X = other t A X.x X.z :=
  Site.ext' rfl rfl (eq_sub_of_add_eq a.u) (eq_sub_of_add_eq a.p)
    (eq_sub_of_add_eq a.q) (eq_sub_of_add_eq a.r)

lemma Across.unique (a : Across t A X) (b : Across t B X)
    (x : A.x=B.x) (z : A.z=B.z) : A=B :=
  a.eq_other.trans (by rw [x,z];exact b.eq_other.symm)

variable [CharP K 2]

lemma self_left (x y : K) : x+(x+y)=y :=
  by rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

lemma collapse (x y z : K) : (x+y)+(x+z)=y+z :=
  by rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

lemma collapse' (x y z : K) : (x+z)+(y+z)=x+y :=
  by rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

lemma square_add (x y : K) : (x+y)^2=x^2+y^2 := by
  simpa only [pow_one] using add_pow_char_pow x y 2 1

lemma lin_add (t : ℕ) (x y a : K) : lin t (x+y) a = lin t x a + lin t y a := by
  unfold lin;rw [square_add];ring

lemma Across.du (a : Across t A X) (b : Across t B X) (z : A.z=B.z) :
    A.u+B.u = lin t (A.x+B.x) X.z := by
  rw [← collapse' A.u B.u X.u,a.u,b.u,z,collapse',lin_add]

lemma Across.dp (a : Across t A X) (b : Across t B X) (z : A.z=B.z) :
    A.p+B.p = (A.x+B.x)*X.x := by
  rw [← collapse' A.p B.p X.p,a.p,b.p,z,collapse',add_mul]

lemma Across.dq (a : Across t A X) (b : Across t B X) :
    A.q+B.q = (A.x+B.x)^2*X.x := by
  rw [← collapse' A.q B.q X.r,a.q,b.q,square_add,add_mul]

lemma Across.dr (a : Across t A X) (b : Across t B X) :
    A.r+B.r = (A.x+B.x)*X.x^2 := by
  rw [← collapse' A.r B.r X.q,a.r,b.r,add_mul]

lemma Step.nonzero (a : Step t L A B) : A.x+B.x ≠ 0 :=
  fun q => a.adj.ne (CharTwo.add_eq_zero.mp q)

lemma Context.frob [Fintype K] (s : Context t L) (a b : K) :
    (a+b)^(t^12)=a^(t^12)+b^(t^12) := by
  obtain ⟨j,hj⟩ := s.two
  rw [hj,← pow_mul,add_pow_char_pow]

variable [Fintype K] [DecidableEq K]

lemma Context.in_circle (s : Context t L) (a : L.Adj h g) : h+g ∈ circle K t :=
  mem_circle.mpr (s.along a)

lemma Context.lin_image (s : Context t L) (hh : h ∈ circle K t) (a : K) :
    h^3 * (lin t h a)^(t^12) = lin t h a := by
  have hf : (a^(t^12))^(t^12)=a := by
    rw [← pow_mul,← pow_add,show 12+12=24 by rfl,← s.size, FiniteField.pow_card]
  have hu := mem_circle.mp hh
  rw [pow_succ] at hu
  unfold lin
  rw [s.frob,mul_pow,mul_pow,hf]
  calc
    _ = h^2*a * (h^(t^12)*h) + h*a^(t^12) * (h^(t^12)*h)^2 := by ring
    _ = _ := by rw [hu];ring

lemma Across.step (a : Across t A X) (b : Across t B X) (s : Context t L)
    (z : A.z=B.z) (e : L.Adj A.x B.x) : Step t L A B := by
  refine ⟨e,z,?_,?_,?_⟩
  · rw [a.du b z]
    exact s.lin_image (s.in_circle e) _
  · rw [a.dq b,a.dp b z];ring
  · rw [a.dr b,a.dp b z];ring
end
end PL567.Seed
end

section
/- Liu §2.3: internal roots and cross roots, using the same incidence
   equations for both parts of the graph. -/

namespace PL567.Seed
open Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {t : ℕ} {L : SimpleGraph K}
variable {A B C X Y W : Site K} {h g : K}

lemma Across.same_x (a : Across t A X) (b : Across t B X)
    (c : Across t A Y) (d : Across t B Y) (z : A.z=B.z) (n : A.x≠B.x) :
    X.x=Y.x :=
  mul_left_cancel₀ (show A.x+B.x ≠ 0 from fun p => n (CharTwo.add_eq_zero.mp p))
    ((a.dp b z).symm.trans (c.dp d z))

lemma Across.same_z (a : Across t A X) (b : Across t B X)
    (c : Across t A Y) (d : Across t B Y) (x : X.x=Y.x) (n : X.z≠Y.z) :
    A.z=B.z := by
  have hh : A.z*(X.z+Y.z)=B.z*(X.z+Y.z) := by
    rw [mul_add,mul_add,← collapse (A.x*Y.x),← collapse (B.x*Y.x) (B.z*X.z) (B.z*Y.z)]
    have ha := a.p
    have hb := b.p
    rw [x] at ha hb
    rw [← ha,← hb,← c.p,← d.p,collapse,collapse]
  exact mul_right_cancel₀ (fun e => n (CharTwo.add_eq_zero.mp e)) hh

variable [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma Across.kernel (a : Across t A X) (b : Across t B X)
    (c : Across t A Y) (d : Across t B Y) (z : A.z=B.z) (n : A.x≠B.x) (s : Context t L) :
    (A.x+B.x)*(X.z+Y.z)=(X.z+Y.z)^(t^12) := by
  let h := A.x+B.x
  have hn : h ≠ 0 := fun e => n (CharTwo.add_eq_zero.mp e)
  have he : lin t h X.z = lin t h Y.z := (a.du b z).symm.trans (c.du d z)
  apply mul_left_cancel₀ hn
  apply CharTwo.add_eq_zero.mp
  rw [s.frob]
  have hf := CharTwo.add_eq_zero.mpr he
  unfold lin at hf
  change h*(h*(X.z+Y.z))+h*(X.z^(t^12)+Y.z^(t^12))=0
  linear_combination hf

lemma Across.dir (a : Across t A X) (b : Across t B X)
    (c : Across t A Y) (d : Across t B Y) (z : A.z=B.z) (n : A.x≠B.x) (ne : X≠Y)
    (s : Context t L) : A.x+B.x ∈ circle K t := by
  have hx := a.same_x b c d z n
  have hz : X.z≠Y.z := fun e => ne (a.symm.unique c.symm hx e)
  have h0 : X.z+Y.z ≠ 0 := fun e => hz (CharTwo.add_eq_zero.mp e)
  have hk := a.kernel b c d z n s
  apply mem_circle.mpr
  apply mul_right_cancel₀ h0
  rw [one_mul,pow_succ,mul_assoc,hk,← mul_pow,hk,← pow_mul,← pow_add,
    show 12+12=24 by rfl,← s.size, FiniteField.pow_card]

lemma internal_root (s : Context t L) (ab : Step t L A B) (a : Across t A X) (b : Across t B X)
    (c : Across t A Y) (d : Across t B Y) (ne : X≠Y) :
    ¬ Step t L X Y ∧ (∀ W, Step t L X W → Step t L Y W → False) ∧
      ∀ W, Across t X W → Across t Y W → W=A ∨ W=B := by
  have hx := a.same_x b c d ab.z ab.adj.ne
  have hz : X.z≠Y.z := fun e => ne (a.symm.unique c.symm hx e)
  refine ⟨fun e => e.adj.ne hx,fun _ i j => hz (i.z.trans j.z.symm),?_⟩
  intro W i j
  have zw := a.same_z i.symm c j.symm hx hz
  by_cases ax : A.x=W.x
  · exact Or.inl (a.unique i.symm ax zw).symm
  have h₁ := a.kernel b c d ab.z ab.adj.ne s
  have h₂ := a.kernel i.symm c j.symm zw ax s
  have hw : B.x=W.x :=
    by exact add_left_cancel (mul_right_cancel₀ (fun e => hz (CharTwo.add_eq_zero.mp e)) (h₁.trans h₂.symm))
  exact Or.inr (b.unique i.symm hw (ab.z.symm.trans zw)).symm

omit [DecidableEq K] in
lemma Step.combine (a : Step t L A B) (b : Step t L W B) (s : Context t L) (hw : A.x=W.x) :
    (A.x+B.x)^3 * (A.u+W.u)^(t^12) = A.u+W.u ∧
    A.q+W.q = (A.x+B.x)*(A.p+W.p) ∧
    (A.x+B.x)*(A.r+W.r)=(A.p+W.p)^2 := by
  have bu := b.u
  have bq := b.q
  have br := b.r
  rw [← hw] at bu bq br
  refine ⟨?_,?_,?_⟩
  · rw [← collapse' A.u W.u B.u,s.frob,mul_add,a.u,bu]
  · rw [← collapse' A.q W.q B.q,a.q,bq,← mul_add,collapse']
  · rw [← collapse' A.r W.r B.r,mul_add,a.r,br,← square_add,collapse']

lemma cross_common (s : Context t L) (b : Step t L A B) (c : Step t L A C)
    (n : B.x≠C.x) (wb : Step t L B W) (wc : Step t L C W) : W=A := by
  have hx := (s.square b.adj wb.adj wc.adj.symm c.adj.symm).resolve_right n
  have hz := b.z.trans wb.z
  have hne : A.x+B.x≠A.x+C.x := fun e => n (add_left_cancel e)
  obtain ⟨bu,bq,br⟩ := b.combine wb.symm s hx
  obtain ⟨cu,cq,_⟩ := c.combine wc.symm s hx
  have hu : A.u=W.u := by
    apply CharTwo.add_eq_zero.mp
    by_contra hn
    exact hne (cube_inj s.two (s.in_circle b.adj) (s.in_circle c.adj)
      (mul_right_cancel₀ (pow_ne_zero _ hn) (bu.trans cu.symm)))
  have hp : A.p+W.p=0 := by
    by_contra hn
    exact hne (mul_right_cancel₀ hn (bq.symm.trans cq))
  have hq : A.q=W.q := CharTwo.add_eq_zero.mp (by rw [bq,hp,mul_zero])
  have hr : A.r=W.r := by
    rw [hp,zero_pow (by decide : 2 ≠ 0)] at br
    exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp br).resolve_left b.nonzero)
  exact (Site.ext' hx hz hu (CharTwo.add_eq_zero.mp hp) hq hr).symm

lemma same_pages (s : Context t L) (b : Step t L A B) (c : Step t L A C)
    (bx : Across t B X) (cx : Across t C X) (ne : B≠C) :
    ¬ Step t L B C ∧ (∀ W, Step t L B W → Step t L C W → W=A) ∧
      ∀ Y, Across t B Y → Across t C Y → Y=X := by
  have bz := b.z.symm.trans c.z
  have n : B.x≠C.x := fun h => ne (bx.unique cx h bz)
  refine ⟨fun h => s.tri b.adj h.adj c.adj,
    fun _ hb hc => cross_common s b c n hb hc,?_⟩
  intro Y by' cy
  by_contra h
  have he := bx.dir cx by' cy bz n (Ne.symm h) s
  exact sum_not_mem s.two (s.in_circle b.adj) (s.in_circle c.adj)
    ((collapse A.x B.x C.x).symm ▸ he)

omit [Fintype K] [DecidableEq K] in
lemma mixed_pages (ab : Step t L A B) (xy : Step t L X Y) (ax : Across t A X)
    (ay : Across t A Y) (bx : Across t B X) :
    ¬ Across t B Y ∧ ∀ W, Step t L B W → Across t W Y → W=A := by
  refine ⟨fun by' => xy.adj.ne (ax.same_x bx ay by' ab.z ab.adj.ne),?_⟩
  intro W bw wy
  have wz := ab.z.trans bw.z
  have hp := bw.q
  rw [← collapse A.q B.q W.q,← collapse A.p B.p W.p,ax.dq bx,ay.dq wy,ax.dp bx ab.z,ay.dp wy wz] at hp
  have hh : (A.x+B.x)*(A.x+W.x)*(X.x+Y.x)=0 := by
    rw [← collapse A.x B.x W.x] at hp
    have he := CharTwo.add_eq_zero.mpr hp
    have hu : ∀ r s a b : K,
        (r^2*a+s^2*b) + (r+s)*(r*a+s*b) =
          r*s*(a+b) + ((r^2*a+s^2*b)+(r^2*a+s^2*b)) := by intros; ring
    rw [hu,CharTwo.add_self_eq_zero,add_zero] at he
    exact he
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right xy.nonzero)).resolve_left ab.nonzero
  exact (ay.unique wy (CharTwo.add_eq_zero.mp he) wz).symm

end
end PL567.Seed
end

section
namespace PL567.Seed
open Finset
noncomputable section

abbrev Vertex (K : Type) := Bool × Site K
variable {K : Type} [Field K] {t : ℕ} {L : SimpleGraph K}
variable {A B X Y : Site K} {i j : Bool}

def graph (t : ℕ) (L : SimpleGraph K) : SimpleGraph (Vertex K) where
  Adj x y := if x.1=y.1 then Step t L x.2 y.2 else Across t x.2 y.2
  symm := ⟨fun x y h => by
    by_cases q : x.1=y.1
    · rw [ite_eq_left q] at h
      rw [ite_eq_left q.symm]; exact h.symm
    · rw [ite_eq_right q] at h
      rw [ite_eq_right (Ne.symm q)]; exact h.symm⟩
  loopless := ⟨fun x h => by
    rw [ite_eq_left rfl] at h
    exact h.adj.ne rfl⟩

lemma same : (graph t L).Adj (i,A) (i,B) ↔ Step t L A B := by simp [graph]

lemma diff (ij : i≠j) : (graph t L).Adj (i,A) (j,B) ↔ Across t A B := by simp [graph,ij]

private lemma dichotomy (ij : i≠j) (k : Bool) : k=i ∨ k=j := by
  cases i <;> cases j <;> cases k <;> simp_all

private def Correct {V : Type} (G : SimpleGraph V) (a b x y : V) : Prop :=
  ¬ G.Adj x y ∧ ∀ w, G.Adj x w → G.Adj y w → w=a ∨ w=b

private lemma Correct.rev {V : Type} {G : SimpleGraph V} {a b x y : V} (p : Correct G a b x y) :
    Correct G b a x y :=
  ⟨p.1, fun w xw yw => (p.2 w xw yw).symm⟩

private lemma Correct.flip {V : Type} {G : SimpleGraph V} {a b x y : V} (p : Correct G a b x y) :
    Correct G a b y x :=
  ⟨fun h => p.1 h.symm, fun w yw xw => p.2 w xw yw⟩

private lemma flip_root {V : Type} {G : SimpleGraph V} {a b x y : V} (p : Pages G a b x y) :
    Pages G b a x y :=
  ⟨p.root.symm,p.xb,p.xa,p.yb,p.ya,p.ne⟩

variable [Fintype K] [DecidableEq K] [CharP K 2]

private lemma within (s : Context t L) (ij : i≠j)
    (p : Pages (graph t L) (i,A) (i,B) (j,X) (j,Y)) :
    Correct (graph t L) (i,A) (i,B) (j,X) (j,Y) := by
  obtain ⟨h,hj,hi⟩ := internal_root s (same.mp p.root) ((diff ij).mp p.xa.symm)
    ((diff ij).mp p.xb.symm) ((diff ij).mp p.ya.symm) ((diff ij).mp p.yb.symm)
    (fun e => p.ne (Prod.ext rfl e))
  refine ⟨fun e => h (same.mp e),?_⟩
  rintro ⟨k,W⟩ xw yw
  rcases dichotomy ij k with rfl|rfl
  · exact (hi W ((diff ij.symm).mp xw) ((diff ij.symm).mp yw)).imp
      (Prod.ext rfl) (Prod.ext rfl)
  · exact False.elim (hj W (same.mp xw) (same.mp yw))

private lemma one_side (s : Context t L) (ij : i≠j)
    (p : Pages (graph t L) (i,A) (j,X) (i,B) (i,Y)) :
    Correct (graph t L) (i,A) (j,X) (i,B) (i,Y) := by
  obtain ⟨h,hi,hj⟩ := same_pages s (same.mp p.xa.symm) (same.mp p.ya.symm)
    ((diff ij).mp p.xb) ((diff ij).mp p.yb) (fun e => p.ne (Prod.ext rfl e))
  refine ⟨fun e => h (same.mp e),?_⟩
  rintro ⟨k,W⟩ xw yw
  rcases dichotomy ij k with rfl|rfl
  · exact Or.inl (Prod.ext rfl (hi W (same.mp xw) (same.mp yw)))
  · exact Or.inr (Prod.ext rfl (hj W ((diff ij).mp xw) ((diff ij).mp yw)))

omit [Fintype K] [DecidableEq K] in
private lemma both_sides (ij : i≠j)
    (p : Pages (graph t L) (i,A) (j,X) (i,B) (j,Y)) :
    Correct (graph t L) (i,A) (j,X) (i,B) (j,Y) := by
  have ab := same.mp p.xa.symm
  have xy := same.mp p.yb.symm
  have ax := (diff ij).mp p.root
  have ay := (diff ij).mp p.ya.symm
  have bx := (diff ij).mp p.xb
  obtain ⟨h,hi⟩ := mixed_pages ab xy ax ay bx
  have hj := (mixed_pages xy ab ax.symm bx.symm ay.symm).2
  refine ⟨fun e => h ((diff ij).mp e),?_⟩
  rintro ⟨k,W⟩ xw yw
  rcases dichotomy ij k with rfl|rfl
  · exact Or.inl (Prod.ext rfl (hi W (same.mp xw) ((diff ij).mp yw.symm)))
  · exact Or.inr (Prod.ext rfl (hj W (same.mp yw) ((diff ij.symm).mp xw.symm)))

private lemma correct (s : Context t L) {a b x y : Vertex K} (p : Pages (graph t L) a b x y) :
    Correct (graph t L) a b x y := by
  obtain ⟨i,A⟩ := a
  obtain ⟨j,B⟩ := b
  obtain ⟨k,X⟩ := x
  obtain ⟨l,Y⟩ := y
  by_cases h : i=j
  · subst j
    have hi : i≠k := by
      rintro rfl
      exact s.tri (same.mp p.xa).adj (same.mp p.root).adj (same.mp p.xb).adj
    have hj : i≠l := by
      rintro rfl
      exact s.tri (same.mp p.ya).adj (same.mp p.root).adj (same.mp p.yb).adj
    have hl := (dichotomy hi l).resolve_left hj.symm
    subst l
    exact within s hi p
  · rcases dichotomy h k with rfl|rfl <;> rcases dichotomy h l with rfl|rfl
    · exact one_side s h p
    · exact both_sides h p
    · exact (both_sides h p.swap).flip
    · exact (one_side s (Ne.symm h) (flip_root p)).rev

theorem safety (s : Context t L) :
    PL567.Safe (graph t L) ∧ (∀ ⦃x y⦄, PL567.D (graph t L) x y → ¬(graph t L).Adj x y) := by
  constructor
  · intro a b x y z ab xa xb ya yb ne xz yz
    exact (correct s (a:=a) (b:=b) (x:=x) (y:=y) ⟨ab,xa,xb,ya,yb,ne⟩).2 z xz yz
  · rintro x y ⟨a,b,p⟩
    exact (correct s p).1

end
end PL567.Seed
end

section
/- Liu §2.2, quantitative degree and neighbourhood bounds. -/
namespace PL567.Seed
open Finset
noncomputable section

lemma by_fibers {V I : Type} [DecidableEq I] (U : Finset V) (f : V → I) (n : ℕ)
    (h : ∀ i ∈ U.image f, (U.filter fun y => f y=i).card ≤ n) :
    U.card ≤ (U.image f).card * n := by
  calc
    _ = ∑ i ∈ U.image f, (U.filter fun y => f y=i).card := card_eq_sum_card_image f U
    _ ≤ ∑ _i ∈ U.image f, n := sum_le_sum h
    _ = _ := by rw [sum_const,smul_eq_mul]

variable {K : Type} [Field K] [DecidableEq K] [CharP K 2] {t : ℕ} {L : SimpleGraph K}
variable {A B C : Site K} {i : Bool}

def line (t : ℕ) (h : K) : Finset K :=
  insert 0 (Polynomial.nthRootsFinset (t^12-1) (h^3)⁻¹)

omit [CharP K 2] in
lemma line_size (ht : 64 ≤ t) (h : K) : (line t h).card ≤ t^12 := by
  have h₁ : 1<t^12 := one_lt_pow₀ (show 1<t by omega) (by decide)
  unfold line
  apply (card_insert_le _ _).trans
  rw [Polynomial.nthRootsFinset_def]
  have hc := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots (t^12-1) ((h^3)⁻¹))
  omega

omit [CharP K 2] in
lemma Step.line (ab : Step t L A B) (ht : 64 ≤ t) :
    A.u+B.u ∈ PL567.Seed.line t (A.x+B.x) := by
  apply mem_insert.mpr
  by_cases h : A.u+B.u=0
  · exact Or.inl h
  right
  have h₁ : 1<t^12 := one_lt_pow₀ (show 1<t by omega) (by decide)
  have he : (A.x+B.x)^3 * (A.u+B.u)^(t^12-1) = 1 := by
    apply mul_right_cancel₀ h
    rw [one_mul,mul_assoc,← pow_succ,Nat.sub_add_cancel h₁.le,ab.u]
  rw [Polynomial.mem_nthRootsFinset (by omega)]
  exact eq_inv_of_mul_eq_one_right he

omit [DecidableEq K] in
lemma Step.det (ab : Step t L A B) (ac : Step t L A C) (hx : B.x=C.x)
    (hu : A.u+B.u=A.u+C.u) (hp : B.p=C.p) : B=C := by
  have hq : A.q+B.q=A.q+C.q := by rw [ab.q,ac.q,hx,hp]
  have hr : A.r+B.r=A.r+C.r := by
    apply mul_left_cancel₀ ac.nonzero
    rw [ac.r,← hx,← hp,ab.r]
  exact Site.ext' hx (ab.z.symm.trans ac.z) (add_left_cancel hu) hp
    (add_left_cancel hq) (add_left_cancel hr)

variable [Fintype K]
lemma interior_card (s : Context t L) (U : Finset (Vertex K))
    (hu : ∀ y ∈ U, y.1=i ∧ Step t L A y.2) : U.card ≤ t^46 := by
  let f : Vertex K → K := fun y => y.2.x
  have hdeg : (U.image f).card ≤ t^10 := by
    refine s.deg A.x _ ?_
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hu y hy).2.adj
  have hfi : ∀ x ∈ U.image f, (U.filter fun y => f y=x).card ≤ t^12*t^24 := by
    intro x _
    let P := line t (A.x+x) ×ˢ (univ : Finset K)
    have hc : P.card ≤ t^12*t^24 := by
      rw [show P.card = (line t (A.x+x)).card * (univ:Finset K).card from card_product _ _,
        card_univ, s.size]
      exact Nat.mul_le_mul_right _ (line_size s.big _)
    refine le_trans (card_le_card_of_injOn (fun y : Vertex K => (A.u+y.2.u,y.2.p)) ?_ ?_) hc
    · intro y hy
      obtain ⟨hy',hx⟩ := mem_filter.mp hy
      subst x
      exact mem_product.mpr ⟨(hu y hy').2.line s.big,mem_univ _⟩
    · intro y hy z hz eq
      obtain ⟨hy,hx⟩ := mem_filter.mp hy
      obtain ⟨hz,hx'⟩ := mem_filter.mp hz
      have ey := hu _ hy
      have ez := hu _ hz
      exact Prod.ext (ey.1.trans ez.1.symm) (ey.2.det ez.2 (hx.trans hx'.symm)
        (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  exact (by_fibers U f _ hfi).trans ((Nat.mul_le_mul_right _ hdeg).trans_eq (by ring))

omit [Fintype K] [DecidableEq K] [CharP K 2] in
lemma outside_inj {U : Finset (Vertex K)} (hu : ∀ y ∈ U, y.1≠i ∧ Across t y.2 A)
    {y z : Vertex K} (hy : y ∈ U) (hz : z ∈ U)
    (hx : y.2.x=z.2.x) (h : y.2.z=z.2.z) : y=z := by
  have e : y.1=z.1 := by
    have h1 := (hu y hy).1
    have h2 := (hu z hz).1
    exact (Bool.eq_not_of_ne h1).trans (Bool.eq_not_of_ne h2).symm
  exact Prod.ext e ((hu y hy).2.unique (hu z hz).2 hx h)

omit [DecidableEq K] [CharP K 2] in
lemma exterior_card (s : Context t L) (U : Finset (Vertex K))
    (hu : ∀ y ∈ U, y.1≠i ∧ Across t y.2 A) : U.card ≤ t^48 := by
  have he : (univ : Finset (K × K)).card=t^48 := by
    rw [card_univ,Fintype.card_prod,s.size]; ring
  rw [← he]
  refine card_le_card_of_injOn (fun y => (y.2.x,y.2.z)) (fun _ _ => mem_univ _) ?_
  intro y hy z hz h
  exact outside_inj hu hy hz (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma exterior_sparse (s : Context t L) (U : Finset (Vertex K))
    (hu : ∀ y ∈ U, y.1≠i ∧ Across t y.2 A)
    (hs : ∀ y ∈ U, ∀ z ∈ U, ¬ (graph t L).Adj y z) : U.card ≤ 11*t^46 := by
  let f : Vertex K → K := fun y => y.2.z
  have hz : (U.image f).card ≤ t^24 := (card_le_univ _).trans_eq s.size
  have hfi : ∀ x ∈ U.image f, (U.filter fun y => f y=x).card ≤ 11*t^22 := by
    intro x _
    let W := U.filter fun y => f y=x
    let g : Vertex K → K := fun y => y.2.x
    have hi : Set.InjOn g W := by
      intro y hy z hz h
      obtain ⟨hy,hx⟩ := mem_filter.mp hy
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact outside_inj hu hy hz h (hx.trans he.symm)
    change W.card ≤ _
    rw [← card_image_of_injOn hi]
    by_contra! hb
    obtain ⟨a,ha,b,hb',e⟩ := s.sparse _ hb.le
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb'
    obtain ⟨hy,hx⟩ := mem_filter.mp hy
    obtain ⟨hz,hx'⟩ := mem_filter.mp hz
    have ey := hu _ hy
    have ez := hu _ hz
    have hfst : y.1=z.1 := (Bool.eq_not_of_ne ey.1).trans (Bool.eq_not_of_ne ez.1).symm
    apply hs y hy z hz
    change (if y.1=z.1 then Step t L y.2 z.2 else Across t y.2 z.2)
    rw [ite_eq_left hfst]
    exact ey.2.step ez.2 s (hx.trans hx'.symm) e
  exact (by_fibers U f _ hfi).trans ((Nat.mul_le_mul_right _ hz).trans_eq (by ring))

lemma split_card (s : Context t L) (U : Finset (Vertex K))
    (hu : ∀ y ∈ U, (graph t L).Adj (i,A) y) :
    U.card ≤ 2*t^48 ∧
    ((∀ y ∈ U, ∀ z ∈ U, ¬ (graph t L).Adj y z) → U.card ≤ 12*t^46) := by
  let I := U.filter fun y => y.1=i
  let E := U.filter fun y => ¬y.1=i
  have heq : I.card+E.card=U.card := card_filter_add_card_filter_not _
  have hi : I.card ≤ t^46 := by
    refine interior_card (i:=i) (A:=A) s I ?_
    rintro ⟨j,B⟩ h
    obtain ⟨h,hj⟩ := mem_filter.mp h
    change j=i at hj
    subst j
    exact ⟨rfl,same.mp (hu _ h)⟩
  have he : ∀ y ∈ E, y.1≠i ∧ Across t y.2 A := by
    rintro ⟨j,B⟩ h
    obtain ⟨h,hj⟩ := mem_filter.mp h
    exact ⟨hj,(diff hj).mp (hu _ h).symm⟩
  constructor
  · have h := exterior_card s E he
    have hm := pow_le_pow_right₀ (show 1≤t from le_trans (by decide) s.big) (by decide : 46 ≤ 48)
    omega
  · intro hs
    have hh := exterior_sparse s E he (fun y hy z hz => hs y (mem_filter.mp hy).1 z (mem_filter.mp hz).1)
    omega

lemma degrees (s : Context t L) (x : Vertex K) :
    t^48 ≤ ((graph t L).neighborSet x).ncard ∧ ((graph t L).neighborSet x).ncard ≤ 2*t^48 := by
  classical
  obtain ⟨i,A⟩ := x
  rw [Set.ncard_eq_toFinset_card']
  constructor
  · have he : (univ : Finset (K × K)).card=t^48 := by
      rw [card_univ,Fintype.card_prod,s.size];ring
    rw [← he]
    refine card_le_card_of_injOn (fun u : K × K => (!i, other t A u.1 u.2)) ?_ ?_
    · intro u _
      apply Set.mem_toFinset.mpr
      rw [SimpleGraph.mem_neighborSet]
      exact (diff (by cases i <;> decide)).mpr (other_across t A _ _).symm
    · intro u _ v _ h
      exact Prod.ext (congrArg (fun w : Vertex K => w.2.x) h) (congrArg (fun w : Vertex K => w.2.z) h)
  · apply (split_card (i:=i) (A:=A) s _ _).1
    intro y hy
    exact (SimpleGraph.mem_neighborSet _ _ _).mp (Set.mem_toFinset.mp hy)
end
end PL567.Seed
end

section
/- Seed graph theorem, P. Liu, A superquadratic Ramsey lower bound for the
   single-edge subdivision of K4, arXiv-style note (13 December 2026), §2.
   Our implementation specializes the parameter r to twelfth powers and
   uses Harris correlation to condition away surviving squares. -/
namespace PL567.Seed
open Finset
noncomputable section

private def flatten (K : Type) : Site K ≃ (K × K × K × K × K × K) where
  toFun v := (v.x,v.z,v.u,v.p,v.q,v.r)
  invFun v := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem exists_seed (t : ℕ) (ht : 64 ≤ t) (htwo : ∃ j : ℕ, t=2^j) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      Fintype.card V = 2 * t^144 ∧ PL567.Safe G ∧
      (∀ ⦃x y⦄, PL567.D G x y → ¬G.Adj x y) ∧
      (∀ x, t^48 ≤ (G.neighborSet x).ncard ∧ (G.neighborSet x).ncard ≤ 2*t^48) ∧
      (∀ x, ∀ A : Finset V, (∀ y ∈ A, G.Adj x y) →
        (∀ y ∈ A, ∀ z ∈ A, ¬G.Adj y z) → A.card ≤ 12*t^46) := by
  classical
  obtain ⟨j,hj⟩ := htwo
  have hj' : j≠0 := by
    rintro rfl
    norm_num [hj] at ht
  let K := GaloisField 2 (j*24)
  let _ : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K=t^24 := by
    rw [← Nat.card_eq_fintype_card, hj, ← pow_mul]
    exact GaloisField.card 2 (j*24) (Nat.mul_ne_zero hj' (by decide))
  obtain ⟨L,he,h3,h4,hd,ha⟩ := directions t ht K hc ⟨j,hj⟩
  have s : Context t L := ⟨ht,⟨j,hj⟩,hc,he,h3,h4,hd,ha⟩
  refine ⟨Vertex K,inferInstance,graph t L,?_,(safety s).1,(safety s).2,degrees s,?_⟩
  · unfold Vertex
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_congr (flatten K)]
    simp only [Fintype.card_prod,hc]
    ring
  · rintro ⟨i,X⟩ A hA
    exact (split_card (i:=i) (A:=X) s A hA).2

end
end PL567.Seed
end

section
/- Conditioning a finite law on a legal set, followed by a dependent draw.
   All assertions concern the associated finite sums, with no measurability
   or implicit support assumptions. -/
namespace PL567.Law
open Finset
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] (D : Law A)

lemma subtype_mass (p : A → Prop) [DecidablePred p] :
    ∑ a : Subtype p, D.prob a.val = D.P p := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp : ∀ a, a ∈ univ.filter p ↔ p a)]
  unfold P E
  simp only [mul_ite,mul_one,mul_zero,sum_filter]

def select (p : A → Prop) [DecidablePred p] (h : D.P (fun a => ¬p a) ≤ 1/2) :
    Law {a // p a} where
  prob a := D.prob a.val / D.P p
  nn a := div_nonneg (D.nn _) (D.P_nn _)
  mass := by
    have pos : 0 < D.P p := by linarith only [D.P_compl p,h]
    rw [← sum_div,D.subtype_mass p,div_self pos.ne']

theorem P_select (p : A → Prop) [DecidablePred p] (h : D.P (fun a => ¬p a) ≤ 1/2)
    (F : A → Prop) :
    (D.select p h).P (fun a => F a.val) ≤ 2 * D.P F := by
  have half : 1/2 ≤ D.P p := by linarith only [D.P_compl p,h]
  have pos : 0 < D.P p := by linarith only [half]
  have eq : (D.select p h).P (fun a => F a.val) = D.P (fun a => p a ∧ F a) / D.P p := by
    unfold P E
    simp only [select,div_mul_eq_mul_div,← sum_div]
    rw [← Finset.sum_subtype (univ.filter p)
      (by simp : ∀ a, a ∈ univ.filter p ↔ p a) (fun a => D.prob a * (if F a then 1 else 0))]
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro a _
    by_cases hp : p a <;> by_cases hf : F a <;> simp [hp,hf]
  rw [eq,div_le_iff₀ pos]
  apply le_trans (Law.P_mono (D:=D) (F:=fun a => p a ∧ F a) (G:=F) fun _ e => e.2)
  linarith only [mul_le_mul_of_nonneg_left half (D.P_nn F)]

theorem P_select_bound (p : A → Prop) [DecidablePred p]
    (h : D.P (fun a => ¬p a) ≤ 1/2) (F : Subtype p → Prop) (G : A → Prop)
    (imp : ∀ a (ha : p a), F ⟨a,ha⟩ → G a) :
    (D.select p h).P F ≤ 2 * D.P G :=
  (P_mono (D:=D.select p h) (F:=F) (G:=fun a => G a.val) (fun a => imp a.val a.property)).trans
    (D.P_select p h G)

variable {B : A → Type} [∀ a, Fintype (B a)] (M : ∀ a, Law (B a))

def bind : Law (Σ a, B a) where
  prob x := D.prob x.1 * (M x.1).prob x.2
  nn x := mul_nonneg (D.nn _) ((M x.1).nn _)
  mass := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ D.mass
    apply sum_congr rfl
    intro a _
    change (∑ y : B a, D.prob a * (M a).prob y) = D.prob a
    rw [←mul_sum,(M a).mass,mul_one]

theorem E_bind (f : (Σ a, B a) → ℝ) :
    (D.bind M).E f = D.E (fun a => (M a).E (fun b => f ⟨a,b⟩)) := by
  unfold E
  rw [Fintype.sum_sigma]
  simp only [bind,mul_assoc,mul_sum]

theorem P_bind (F : (Σ a, B a) → Prop) :
    (D.bind M).P F = D.E (fun a => (M a).P (fun b => F ⟨a,b⟩)) := E_bind ..

theorem P_bind_bound (F : (Σ a, B a) → Prop) {b : ℝ}
    (localBound : ∀ a, (M a).P (fun x => F ⟨a,x⟩) ≤ b) : (D.bind M).P F ≤ b :=
  (D.P_bind M F).le.trans ((E_mono (D:=D) (g:=fun _ => b) localBound).trans (D.E_const b).le)

theorem P_bind_except (F : (Σ a, B a) → Prop) (G : A → Prop) {b : ℝ}
    (b0 : 0 ≤ b) (localBound : ∀ a, ¬G a → (M a).P (fun x => F ⟨a,x⟩) ≤ b) :
    (D.bind M).P F ≤ D.P G + b := by
  rw [D.P_bind]
  refine le_trans (E_mono (g:=fun a => (if G a then 1 else 0) + b) ?_) ?_
  · intro a
    by_cases h : G a
    · rw [ite_eq_left h]
      exact ((M a).P_le _).trans (le_add_of_nonneg_right b0)
    · rw [ite_eq_right h,zero_add]
      exact localBound a h
  · rw [D.E_add,D.E_const];exact le_rfl

end
end PL567.Law
end

section
/- Bounds for independent categorical, rather than Bernoulli, trials. -/
namespace PL567.Law
open Finset
open scoped Classical
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

omit [Fintype I] [DecidableEq I] in
theorem E_sum (D : Law A) {ι : Type} (X : Finset ι) (f : ι → A → ℝ) :
    D.E (fun a => ∑ i ∈ X, f i a) = ∑ i ∈ X, D.E (f i) := by
  simp only [E,mul_sum]
  rw [sum_comm]

theorem P_miss (D : I → Law A) (F : I → A → Prop) (S : Finset I) {c : ℝ}
    (h : ∀ i ∈ S, c ≤ (D i).P (F i)) :
    (pi D).P (fun t => ∀ i, ¬ F i (t i)) ≤ Real.exp (-(S.card:ℝ)*c) := by
  let b := fun i => if i ∈ S then -c else 0
  rw [P_pi D (fun i x => ¬ F i x)]
  have u (i : I) (_ : i ∈ (univ : Finset I)) :
      (D i).P (fun x => ¬ F i x) ≤ Real.exp (b i) := by
    unfold b
    split
    · next hi => linarith only [(D i).P_compl (F i),h i hi,Real.add_one_le_exp (-c)]
    · rw [Real.exp_zero]; exact P_le ..
  have t := prod_le_prod₀ (fun i _ => P_nn _ _) u
  rw [← Real.exp_sum] at t
  simpa [b,sum_ite_mem,neg_mul] using t

omit [Fintype I] [DecidableEq I] in
lemma mgf_short (D : Law A) (f : A → ℝ) {q : ℝ} (hq : 0 < q)
    (l : ∀ a, 0 ≤ f a) (u : ∀ a, f a ≤ q) :
    D.E (fun a => Real.exp ((1/(2*q)) * f a)) ≤ Real.exp ((1/q) * D.E f) := by
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← D.E_scale]
  conv_rhs => rhs; rw [← D.E_const 1]
  rw [← D.E_add]
  apply E_mono
  intro a
  have h : 0 ≤ (1/(2*q)) * f a := mul_nonneg (by positivity) (l a)
  have b : (1/(2*q)) * f a ≤ 1/2 := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith only [u a]
  let x := (1/(2*q)) * f a
  have low : 0 ≤ x := h
  have sh : x ≤ 1/2 := b
  refine le_trans (Real.exp_bound_div_one_sub_of_interval h (by linarith)) ?_
  rw [show (1/q) * f a = 2 * x by unfold x; field_simp]
  apply (div_le_iff₀ (by linarith only [b] : 0 < 1-1/(2*q)*f a)).mpr
  change 1 ≤ (2*x+1)*(1-x)
  nlinarith only [low,sh]

theorem P_upper (D : I → Law A) (f : I → A → ℝ) {q y : ℝ} (hq : 0 < q)
    (l : ∀ i a, 0 ≤ f i a) (u : ∀ i a, f i a ≤ q)
    (h : 4 * (∑ i, (D i).E (f i)) ≤ y) :
    (pi D).P (fun t => y < ∑ i, f i (t i)) ≤ Real.exp (-y/(4*q)) := by
  let r := 1/(2*q)
  have rp : 0 ≤ r := by unfold r; positivity
  have mg : (pi D).E (fun t => Real.exp (r * ∑ i, f i (t i))) ≤
      Real.exp (1/q * ∑ i, (D i).E (f i)) := by
    simp only [mul_sum,Real.exp_sum]
    rw [E_pi D (fun i a => Real.exp (r * f i a))]
    exact prod_le_prod₀
      (fun i _ => sum_nonneg fun a _ => mul_nonneg ((D i).nn _) (Real.exp_pos _).le)
      (fun i _ => mgf_short (D i) (f i) hq (l i) (u i))
  have bound : (pi D).P (fun t => y < ∑ i, f i (t i)) * Real.exp (r*y) ≤
      (pi D).E (fun t => Real.exp (r * ∑ i, f i (t i))) := by
    rw [mul_comm,P,← E_scale]
    apply E_mono
    intro t
    by_cases ht : y < ∑ i, f i (t i)
    · simp only [ht,ite_true,mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le rp)
    · simp only [ht,ite_false,mul_zero]
      exact (Real.exp_pos _).le
  apply le_of_mul_le_mul_right _ (Real.exp_pos (r*y))
  refine (bound.trans mg).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold r
  field_simp
  linarith only [h]

end
end PL567.Law
end

section
/- Controlling pairs with equal or directly adjacent labels by codegrees. -/
open SimpleGraph Finset
open scoped Classical
namespace PL567
noncomputable section

variable {U V : Type}

def pairs (X Y : Finset U) (R : U → U → Prop) :=
  ((X ×ˢ Y).filter fun p => R p.1 p.2).card

theorem pairs.sum (X Y : Finset U) (R : U → U → Prop) :
    pairs X Y R = ∑ x ∈ X, (Y.filter (R x)).card := by
  unfold pairs
  have a := Finset.sum_product X Y (fun p => if R p.1 p.2 then 1 else (0:ℕ))
  simpa [Finset.sum_boole] using a

theorem pairs.mono {X Y : Finset U} {R S : U → U → Prop}
    (h : ∀ x ∈ X, ∀ y ∈ Y, R x y → S x y) : pairs X Y R ≤ pairs X Y S := by
  apply card_le_card
  intro a ha
  obtain ⟨m,e⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨m,h _ (mem_product.mp m).1 _ (mem_product.mp m).2 e⟩

theorem pairs.union (X Y : Finset U) (R S : U → U → Prop) :
    pairs X Y (fun x y => R x y ∨ S x y) ≤ pairs X Y R + pairs X Y S := by
  let q (F : U → U → Prop) (a : U × U) : ℕ := if F a.1 a.2 then 1 else 0
  have eq (F : U → U → Prop) : pairs X Y F = ∑ a ∈ X ×ˢ Y, q F a := by
    unfold q pairs
    rw [← sum_filter]
    simp
  rw [eq,eq R,eq S,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  unfold q
  by_cases h : R a.1 a.2 <;> by_cases t : S a.1 a.2 <;> simp [h,t]

theorem pairs.moment (X Y : Finset U) (R : U → U → Prop) :
    pairs X Y R ^ 2 ≤ X.card * (∑ y ∈ Y, ∑ z ∈ Y, (X.filter fun x => R x y ∧ R x z).card) := by
  let c (x y : U) := if R x y then 1 else (0:ℕ)
  have eq : ∀ x, (Y.filter (R x)).card = ∑ y ∈ Y, c x y := by
    intro x
    unfold c
    rw [← sum_filter]; simp
  have h : (∑ x ∈ X, (Y.filter (R x)).card)^2 ≤
      X.card * (∑ x ∈ X, (Y.filter (R x)).card^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℕ)) (fun x => (Y.filter (R x)).card)
  rw [pairs.sum]
  refine h.trans (Nat.mul_le_mul_left _ (le_of_eq ?_))
  simp_rw [eq,sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have v (x : U) : c x y * c x z = if R x y ∧ R x z then 1 else 0 := by
    unfold c
    split <;> split <;> simp_all
  simp_rw [v,Finset.sum_boole,Nat.cast_id]

theorem pairs.codegree (X Y : Finset U) (R : U → U → Prop) (a H : ℕ)
    (π : U → V)
    (size : ∀ y ∈ Y, (Y.filter fun z => π y = π z).card ≤ H)
    (two : ∀ y ∈ Y, ∀ z ∈ Y, π y ≠ π z → (X.filter fun x => R x y ∧ R x z).card ≤ H)
    (hx : 2*a^2*H ≤ X.card) (hy : 2*a^2*H ≤ Y.card) :
    a * pairs X Y R ≤ X.card * Y.card := by
  let f := fun y z => (X.filter fun x => R x y ∧ R x z).card
  have row (y : U) (iy : y ∈ Y) :
      ∑ z ∈ Y, f y z ≤ H * X.card + Y.card * H := by
    have l (z : U) (iz : z ∈ Y) : f y z ≤ (if π y = π z then X.card else 0) + H := by
      split
      · exact (card_filter_le ..).trans (Nat.le_add_right ..)
      · next ne => simpa using two y iy z iz ne
    apply (sum_le_sum l).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    simpa using Nat.mul_le_mul_right X.card (size y iy)
  have m := (sum_le_sum row)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at m
  have p := (pairs.moment X Y R).trans (Nat.mul_le_mul_left X.card m)
  have h₁ := Nat.mul_le_mul_right (X.card * Y.card^2) hx
  have h₂ := Nat.mul_le_mul_right (X.card^2 * Y.card) hy
  have v := Nat.mul_le_mul_left (a^2) p
  have u : (a*pairs X Y R)^2 ≤ (X.card*Y.card)^2 := by
    linarith only [h₁,h₂,v]
  by_contra! w
  exact (Nat.pow_lt_pow_left w (by decide : 2 ≠ 0)).not_ge u

namespace Frame
variable {p : Frame U V} [Fintype U] [Fintype V] {q : ℕ}

theorem Profile.lift (h : p.Profile q) (A : Finset V) (X : Finset U) :
    (X.filter fun x => p.label x ∈ A).card ≤ A.card * Scale.M q := by
  have sub : (X.filter fun x => p.label x ∈ A) ⊆
      A.biUnion (fun z => univ.filter fun x => p.label x = z) := by
    intro x hx
    exact mem_biUnion.mpr ⟨p.label x,(mem_filter.mp hx).2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simp [h.fiber]

theorem Profile.meet (h : p.Profile q) {a b : V} (ne : a ≠ b) (X : Finset U) :
    (X.filter fun x => p.F a x ∧ p.F b x).card ≤ q^2 * Scale.M q := by
  let T := univ.filter fun z => p.P.Adj a z ∧ p.P.Adj b z
  have e : (X.filter fun x => p.F a x ∧ p.F b x) =
      (X.filter fun x => p.label x ∈ T) := by ext; simp only [T,mem_filter,mem_univ,true_and]; rfl
  rw [e]
  exact (h.lift _ X).trans (Nat.mul_le_mul_right _ (h.common ne))

def Close (p : Frame U V) (x y : U) := ¬ p.Apart x y

theorem Profile.close (h : p.Profile q) (X Y : Finset U)
    (hx : 2 * 100^2 * ((q^2+2) * Scale.M q) ≤ X.card)
    (hy : 2 * 100^2 * ((q^2+2) * Scale.M q) ≤ Y.card) :
    100 * pairs X Y p.Close ≤ X.card * Y.card := by
  refine pairs.codegree X Y _ _ _ p.label ?_ ?_ hx hy
  · intro y _
    have m := h.fiber (p.label y)
    have l : (Y.filter fun z => p.label y = p.label z) ⊆
        (univ.filter fun z => p.label z = p.label y) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.symm⟩
    exact (card_le_card l).trans (m.le.trans (Nat.le_mul_of_pos_left _ (by omega)))
  · intro y _ z _ ne
    let T := univ.filter fun w => p.P.Adj (p.label y) w ∧ p.P.Adj (p.label z) w
    let B := insert (p.label y) (insert (p.label z) T)
    have bc : B.card ≤ q^2 + 2 := by
      have h₁ := card_insert_le (p.label y) (insert (p.label z) T)
      have h₂ := card_insert_le (p.label z) T
      have h₃ : T.card ≤ q^2 := h.common ne
      unfold B
      omega
    refine le_trans (card_le_card ?_) ((h.lift B X).trans (Nat.mul_le_mul_right _ bc))
    intro x h'
    obtain ⟨ix,hy',hz'⟩ := mem_filter.mp h'
    refine mem_filter.mpr ⟨ix,?_⟩
    by_cases a : p.label x = p.label y
    · exact mem_insert.mpr (.inl a)
    by_cases b : p.label x = p.label z
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl b)))
    have u : p.P.Adj (p.label x) (p.label y) := Classical.byContradiction (fun t => hy' ⟨a,t⟩)
    have v : p.P.Adj (p.label x) (p.label z) := Classical.byContradiction (fun t => hz' ⟨b,t⟩)
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_filter.mpr ⟨mem_univ _,u.symm,v.symm⟩))))
end Frame
end
end PL567
end

section
/- Random blocks as in P. Liu (December 13, 2026), Erdős 567, §3.3.
   The exact first moments follow by permutation symmetry. -/

namespace PL567.RandomBlock
open Finset
open scoped Classical
noncomputable section

variable (S : Type) [Fintype S] {V : Type} [Fintype V]

def labels (e : S ↪ V) : Finset V := univ.map e

def contain (A : Finset V) : Finset (S ↪ V) :=
  univ.filter fun e => A ⊆ labels S e

def mass (w : ℝ) (A : Finset V) : ℝ := ∑ _ ∈ contain S A, w

lemma mass_card (w : ℝ) (A : Finset V) :
    mass S w A = ((contain S A).card:ℝ) * w := by simp [mass]

omit [Fintype V] in
lemma labels_card (e : S ↪ V) : (labels S e).card = Fintype.card S := by simp [labels]

omit [Fintype V] in
lemma mem_labels {e : S ↪ V} {x : V} : x ∈ labels S e ↔ ∃ s, e s = x := by
  simp [labels]

lemma mem_contain {A : Finset V} {e : S ↪ V} : e ∈ contain S A ↔ A ⊆ labels S e := by
  simp [contain]

lemma count_symm {A : Finset V} {x y : V} (hx : x ∉ A) (hy : y ∉ A) :
    (contain S (insert x A)).card = (contain S (insert y A)).card := by
  let σ := Equiv.swap x y
  let f := fun e : S ↪ V => e.trans σ.toEmbedding
  have hm (e : S ↪ V) {z : V} (hz : z ∈ labels S e) : σ z ∈ labels S (f e) := by
    obtain ⟨u, rfl⟩ := (mem_labels S).mp hz
    exact (mem_labels S).mpr ⟨u,rfl⟩
  have ha (e : S ↪ V) (he : A ⊆ labels S e) : A ⊆ labels S (f e) := by
    intro z hz
    simpa only [σ,Equiv.swap_apply_of_ne_of_ne (show z ≠ x from fun e => hx (e ▸ hz))
      (show z ≠ y from fun e => hy (e ▸ hz))] using hm e (he hz)
  have hf (e : S ↪ V) : f (f e) = e := by
    ext u
    exact Equiv.swap_apply_self x y _
  refine Finset.card_bij' (fun e _ => f e) (fun e _ => f e) ?_ ?_
    (fun e _ => hf e) (fun e _ => hf e)
  · intro e he
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp ((mem_contain S).mp he)
    exact (mem_contain S).mpr (insert_subset_iff.mpr ⟨by simpa [σ] using hm e h₁,ha e h₂⟩)
  · intro e he
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp ((mem_contain S).mp he)
    exact (mem_contain S).mpr (insert_subset_iff.mpr ⟨by simpa [σ] using hm e h₁,ha e h₂⟩)

theorem count_step {A : Finset V} {x : V} (hx : x ∉ A) :
    (Fintype.card V - A.card) * (contain S (insert x A)).card =
      (Fintype.card S - A.card) * (contain S A).card := by
  calc
    _ = ∑ y ∈ univ \ A, ∑ e ∈ contain S A, if y ∈ labels S e then (1:ℕ) else 0 := by
      have hu : (univ \ A).card = Fintype.card V - A.card := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
      rw [← hu,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun y hy => ?_
      rw [count_symm S hx (mem_sdiff.mp hy).2,sum_boole,Nat.cast_id]
      congr 1
      ext e
      simp [mem_contain,insert_subset_iff,and_comm]
    _ = _ := by
      rw [sum_comm,mul_comm,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun e he => ?_
      rw [sum_boole,Nat.cast_id]
      have hh : ((univ \ A).filter (fun y => y ∈ labels S e)) = labels S e \ A := by
        ext y
        simp [and_comm]
      rw [hh,card_sdiff_of_subset ((mem_contain S).mp he),labels_card]

variable {w : ℝ}

lemma mass_nn (hw : 0 ≤ w) (A : Finset V) : 0 ≤ mass S w A :=
  sum_nonneg fun _ _ => hw

lemma mass_step {A : Finset V} {x : V} (hx : x ∉ A) (hA : A.card ≤ Fintype.card S)
    (w : ℝ) :
    ((Fintype.card V:ℝ) - A.card) * mass S w (insert x A) =
      ((Fintype.card S:ℝ) - A.card) * mass S w A := by
  have hu := congrArg (Nat.cast : ℕ → ℝ) (count_step S hx)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (card_le_univ _),Nat.cast_sub hA] at hu
  rw [mass_card,mass_card,←mul_assoc,hu,mul_assoc]

lemma mass_single (x : V) (w : ℝ) :
    (Fintype.card V:ℝ) * mass S w {x} =
      (Fintype.card S:ℝ) * Fintype.card (S ↪ V) * w := by
  have h := mass_step S (x:=x) (notMem_empty x) (by simp) w
  have he : contain S (∅ : Finset V) = univ := by simp [contain]
  rw [mass_card S w ∅,he,card_univ] at h
  simpa [mul_assoc] using h


lemma mass_ratio (hw : 0 ≤ w) (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    {A : Finset V} (ha : A.Nonempty) {x : V} (hx : x ∉ A) :
    mass S w (insert x A) ≤
      ((Fintype.card S:ℝ) - 1) / ((Fintype.card V:ℝ) - 1) * mass S w A := by
  have hq' : (2:ℝ) ≤ Fintype.card S := by exact_mod_cast hq
  have hn' : (Fintype.card S:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hk : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
  have hl : (A.card:ℝ) < Fintype.card V := by
    exact_mod_cast (card_lt_univ_of_notMem hx)
  by_cases hu : A.card ≤ Fintype.card S
  · have h := mass_step S hx hu w
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    rw [← mul_assoc,h]
    have h' : ((Fintype.card S:ℝ) - A.card) * ((Fintype.card V:ℝ) - 1) ≤
        ((Fintype.card V:ℝ) - A.card) * ((Fintype.card S:ℝ) - 1) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hk)]
    linarith only [mul_le_mul_of_nonneg_right h' (mass_nn S hw A)]
  · have hz : contain S (insert x A) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      have hp := card_le_card (insert_subset_iff.mp ((mem_contain S).mp he)).2
      rw [labels_card] at hp
      contradiction
    rw [mass_card _ _ (insert x A),hz,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (mass_nn S hw _)

theorem mass_many (hw : 0 ≤ w) (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    {μ : ℝ} (hm : 1 ≤ μ) {x : V} (hμ : mass S w {x} ≤ μ)
    {Y : Finset V} (hY : Y.Nonempty) (hx : x ∉ Y) :
    mass S w (insert x Y) ≤
      (((Fintype.card S:ℝ) - 1) / ((Fintype.card V:ℝ) - 1) * μ)^Y.card := by
  let c := ((Fintype.card S:ℝ) - 1) / ((Fintype.card V:ℝ) - 1)
  have hq' : (2:ℝ) ≤ Fintype.card S := by exact_mod_cast hq
  have hn' : (Fintype.card S:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hc : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  induction Y using Finset.induction_on with
  | empty => simp at hY
  | @insert y Y hy ih =>
    have hxy : x ≠ y := fun e => hx (mem_insert.mpr (Or.inl e))
    have hr : y ∉ insert x Y := by simp [hxy.symm,hy]
    rw [Finset.insert_comm,card_insert_of_notMem hy,pow_succ']
    refine (mass_ratio S hw hq hn (insert_nonempty x Y) hr).trans ?_
    by_cases he : Y.Nonempty
    · have hi := ih he (fun h => hx (mem_insert_of_mem h))
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      exact hi.trans (le_mul_of_one_le_left ((mass_nn S hw _).trans hi) hm)
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty,pow_zero,mul_one]
      exact mul_le_mul_of_nonneg_left hμ hc

def rho (q n : ℕ) (μ : ℝ) := ((q:ℝ)-1) / ((n:ℝ)-1) * μ

lemma rho_nonneg {q n : ℕ} {μ : ℝ} (hq : 2 ≤ q) (hn : q ≤ n) (hμ : 0 ≤ μ) :
    0 ≤ rho q n μ := by
  have h1 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hμ

lemma rho_le {q n : ℕ} {μ : ℝ} (hq : 2 ≤ q) (hn : q ≤ n) (hμ : 0 ≤ μ) :
    rho q n μ ≤ (q:ℝ) * μ / n := by
  have h1 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (q:ℝ) ≤ n := by exact_mod_cast hn
  rw [←div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right ?_ hμ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

def intensity (S V : Type) [Fintype S] [Fintype V] (μ : ℝ) : ℝ :=
  Fintype.card V * μ / (Fintype.card S * Fintype.card (S ↪ V) : ℝ)

theorem calibrated (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    (μ : ℝ) (x : V) :
    mass S (intensity S V μ) {x} = μ := by
  haveI : Nonempty (S ↪ V) := Function.Embedding.nonempty_of_card_le hn
  have hq' : (0:ℝ) < Fintype.card S := by exact_mod_cast (by omega : 0 < Fintype.card S)
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have he' : (0:ℝ) < Fintype.card (S ↪ V) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hn'.ne'
  rw [mass_single,intensity,mul_div_cancel₀ _ (mul_pos hq' he').ne']


end
end PL567.RandomBlock
end

section
/- P. Liu, Erdős 567, §3.3. A local conditioning budget for random injections.
   The rooted incidence estimate also counts degenerate configurations.
   The conditioning event itself excludes only the prescribed faults. -/

namespace PL567.RandomBlock
open Finset
open scoped Classical
noncomputable section

variable (S V : Type) [Fintype S] [Fintype V]

def trials : Finset (S ↪ V) := univ

def bern (w : ℝ) : (S ↪ V) → ℝ := fun _ => w

structure Rates (w μ : ℝ) : Prop where
  seed : 2 ≤ Fintype.card S
  size : Fintype.card S ≤ Fintype.card V
  nn : 0 ≤ w
  mean : 1 ≤ μ
  point : ∀ x : V, mass S w {x} = μ
  pair_cap : rho (Fintype.card S) (Fintype.card V) μ ≤ 1

variable {V}

def pair (x y : V) : Finset (S ↪ V) :=
  if x ≠ y then contain S {x,y} else ∅

lemma mem_pair {x y : V} {i : S ↪ V} :
    i ∈ pair S x y ↔ x ≠ y ∧ x ∈ labels S i ∧ y ∈ labels S i := by
  by_cases h : x = y <;> simp [pair,h,mem_contain,insert_subset_iff]

def fault (b : Finset (S ↪ V)) : Prop :=
  (∃ i j : S ↪ V, ∃ x y : V, i ≠ j ∧ i ∈ pair S x y ∧ j ∈ pair S x y ∧ b = {i,j}) ∨
  (∃ i j k : S ↪ V, ∃ x y z : V, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    i ∈ pair S x y ∧ j ∈ pair S y z ∧ k ∈ pair S z x ∧ b = {i,j,k})

def bad (V : Type) [Fintype V] : Finset (Finset (S ↪ V)) := univ.filter (fault S)

lemma bad_iff {b : Finset (S ↪ V)} : b ∈ bad S V ↔ fault S b := by simp [bad]

lemma bad_nonempty (b : Finset (S ↪ V)) (hb : b ∈ bad S V) : b.Nonempty := by
  rcases (bad_iff S).mp hb with ⟨i,j,x,y,_,_,_,rfl⟩|⟨i,j,k,x,y,z,_,_,_,_,_,_,rfl⟩
  · exact insert_nonempty _ _
  · exact insert_nonempty _ _

lemma clean (U : Finset (S ↪ V)) (hu : avoid (bad S V) U) :
    Clean (fun i : U => i.val) := by
  constructor
  · intro i j x y hx hix hiy hjx hjy
    apply Subtype.ext
    by_contra he
    apply hu {i.val,j.val}
    · exact (bad_iff S).mpr (.inl ⟨i.val,j.val,x,y,he,
        (mem_pair S).mpr ⟨hx,(mem_labels S).mpr hix,(mem_labels S).mpr hiy⟩,
        (mem_pair S).mpr ⟨hx,(mem_labels S).mpr hjx,(mem_labels S).mpr hjy⟩,rfl⟩)
    · simp [insert_subset_iff,i.property,j.property]
  · intro i j k x y z xy yz zx hix hiy hjy hjz hkz hkx
    by_cases a : i.val = j.val
    · exact Or.inl (Subtype.ext a)
    by_cases b : j.val = k.val
    · exact Or.inr (Or.inl (Subtype.ext b))
    by_cases c : k.val = i.val
    · exact Or.inr (Or.inr (Subtype.ext c))
    exfalso
    apply hu {i.val,j.val,k.val}
    · exact (bad_iff S).mpr (.inr ⟨i.val,j.val,k.val,x,y,z,a,b,c,
        (mem_pair S).mpr ⟨xy,(mem_labels S).mpr hix,(mem_labels S).mpr hiy⟩,
        (mem_pair S).mpr ⟨yz,(mem_labels S).mpr hjy,(mem_labels S).mpr hjz⟩,
        (mem_pair S).mpr ⟨zx,(mem_labels S).mpr hkz,(mem_labels S).mpr hkx⟩,rfl⟩)
    · simp [insert_subset_iff,i.property,j.property,k.property]

variable {S} {w μ : ℝ} {i j k : S ↪ V} {x y z : V}

lemma Rates.pos (r : Rates S V w μ) : 0 ≤ rho (Fintype.card S) (Fintype.card V) μ :=
  rho_nonneg r.seed r.size (zero_le_one.trans r.mean)

lemma Rates.pair_le (r : Rates S V w μ) (x y : V) :
    ∑ _ ∈ pair S x y, w ≤ rho (Fintype.card S) (Fintype.card V) μ := by
  unfold pair
  split
  next h =>
    simpa [rho,mass] using mass_many S r.nn r.seed r.size r.mean (r.point x).le
      (singleton_nonempty y) (by simpa using h)
  next => simpa using r.pos

lemma Rates.valid (r : Rates S V w μ) : Valid (bern S V w) := by
  intro e
  obtain ⟨u,v,ne⟩ := Fintype.one_lt_card_iff.mp r.seed
  have hm : e ∈ pair S (e u) (e v) := (mem_pair S).mpr
    ⟨e.injective.ne ne,(mem_labels S).mpr ⟨u,rfl⟩,(mem_labels S).mpr ⟨v,rfl⟩⟩
  exact ⟨r.nn,(single_le_sum (f:=fun _ => w) (fun _ _ => r.nn) hm).trans
    ((r.pair_le _ _).trans r.pair_cap)⟩

lemma local_fault {b : Finset (S ↪ V)} (hb : b ∈ bad S V) (hi : i ∈ b) :
    ∃ x ∈ labels S i, ∃ y ∈ labels S i,
    (∃ j ∈ (pair S x y).erase i, b = {i,j}) ∨
    (∃ z ∈ (univ : Finset V), ∃ j ∈ (pair S y z).erase i,
      ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k}) := by
  rcases (bad_iff S).mp hb with ⟨a,b,x,y,h,u,v,rfl⟩|⟨a,b,c,x,y,z,h,g,l,u,v,o,rfl⟩
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · obtain ⟨_,hx,hy⟩ := (mem_pair S).mp u
      exact ⟨x,hx,y,hy,.inl ⟨b,mem_erase.mpr ⟨h.symm,v⟩,rfl⟩⟩
    · obtain ⟨_,hx,hy⟩ := (mem_pair S).mp v
      exact ⟨x,hx,y,hy,.inl ⟨a,mem_erase.mpr ⟨h,u⟩,Finset.pair_comm _ _⟩⟩
  · simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · obtain ⟨_,hx,hy⟩ := (mem_pair S).mp u
      exact ⟨x,hx,y,hy,.inr ⟨z,mem_univ _,b,mem_erase.mpr ⟨h.symm,v⟩,c,
        mem_erase.mpr ⟨g.symm,mem_erase.mpr ⟨l,o⟩⟩,rfl⟩⟩
    · obtain ⟨_,hy,hz⟩ := (mem_pair S).mp v
      exact ⟨y,hy,z,hz,.inr ⟨x,mem_univ _,c,mem_erase.mpr ⟨g.symm,o⟩,a,
        mem_erase.mpr ⟨l.symm,mem_erase.mpr ⟨h,u⟩⟩,by ext; simp; tauto⟩⟩
    · obtain ⟨_,hz,hx⟩ := (mem_pair S).mp o
      exact ⟨z,hz,x,hx,.inr ⟨y,mem_univ _,a,mem_erase.mpr ⟨l.symm,u⟩,b,
        mem_erase.mpr ⟨h.symm,mem_erase.mpr ⟨g,v⟩⟩,by ext; simp; tauto⟩⟩

section Charging
variable {α β : Type} {s : Finset β} {f : β → ℝ}

def bill (s : Finset β) (f : β → ℝ) (P : β → Prop) := ∑ b ∈ s with P b, f b

lemma charge {J : Finset α} {Q : α → β → Prop}
    (hf : ∀ b, 0 ≤ f b) {g : α → ℝ}
    (h : ∀ a ∈ J, bill s f (Q a) ≤ g a) :
    bill s f (fun b => ∃ a ∈ J, Q a b) ≤ ∑ a ∈ J, g a := by
  refine le_trans ?_ (sum_le_sum h)
  simp_rw [bill,sum_filter]
  rw [sum_comm (s:=J)]
  refine sum_le_sum fun b hb => ?_
  have hn : ∀ a ∈ J, 0 ≤ (if Q a b then f b else 0) :=
    fun a _ => iteInduction (fun _ => hf b) (fun _ => le_rfl)
  by_cases he : ∃ a ∈ J, Q a b
  · rw [ite_eq_left he]
    obtain ⟨a,ha,hu⟩ := he
    simpa [hu] using single_le_sum hn ha
  · simpa [he] using sum_nonneg hn

lemma charge_or {P Q : β → Prop} (hf : ∀ b, 0 ≤ f b) {g h : ℝ}
    (hp : bill s f P ≤ g) (hq : bill s f Q ≤ h) :
    bill s f (fun b => P b ∨ Q b) ≤ g + h := by
  refine le_trans ?_ (add_le_add hp hq)
  unfold bill
  rw [sum_filter,sum_filter,sum_filter,←sum_add_distrib]
  exact sum_le_sum fun b _ => by
    by_cases p : P b <;> by_cases q : Q b <;> simp [p,q,hf b]

lemma charge_one (hf : ∀ b, 0 ≤ f b) (x : β) :
    bill s f (fun b => b = x) ≤ f x := by
  unfold bill
  rw [sum_filter]
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx,hf x]

lemma charge_full {P : β → Prop} (h : ∀ b ∈ s, P b) : ∑ b ∈ s, f b = bill s f P := by
  rw [bill,filter_true_of_mem h]

lemma sum_erase_upper [DecidableEq β] (hf : ∀ b, 0 ≤ f b) (x : β) :
    ∑ b ∈ s.erase x, f b ≤ ∑ b ∈ s, f b :=
  sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun b _ _ => hf b)

end Charging

def fee (q n : ℕ) (ρ : ℝ) : ℝ := (q:ℝ)^2 * (ρ + n*ρ^2)

set_option maxHeartbeats 500000 in
theorem Rates.budget (r : Rates S V w μ) :
    Budget (trials S V) (bern S V w) (bad S V)
      (fee (Fintype.card S) (Fintype.card V) (rho (Fintype.card S) (Fintype.card V) μ)) := by
  refine ⟨bad_nonempty S,?_⟩
  intro i
  let ρ := rho (Fintype.card S) (Fintype.card V) μ
  let f := cost (trials S V) (bern S V w)
  have hf : ∀ b, 0 ≤ f b := cost_nn r.valid _
  have hf' (b : Finset (S ↪ V)) : f b = w ^ b.card := by
    unfold f trials
    rw [cost_prod (subset_univ b)]
    simp [bern]
  let A := (bad S V).filter (fun b => i ∈ b)
  let E := labels S i
  let X := fun x y : V => fun b : Finset (S ↪ V) => ∃ j ∈ (pair S x y).erase i, b = {i,j}
  let Y := fun x y : V => fun b : Finset (S ↪ V) => ∃ z ∈ (univ : Finset V),
      ∃ j ∈ (pair S y z).erase i, ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k}
  have hx (x y : V) : bill A f (X x y) ≤ w * ρ := by
    have hh : ∑ _ ∈ (pair S x y).erase i, w ≤ ρ :=
      (sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) i).trans (r.pair_le x y)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh r.nn)
    rw [mul_sum]
    refine charge (s:=A) (J:=(pair S x y).erase i) (Q:=fun j b => b = {i,j})
      (g:=fun _ => w*w) hf ?_
    intro j hj
    have hn := (mem_erase.mp hj).1.symm
    exact (charge_one (s:=A) hf {i,j}).trans (by rw [hf',card_pair hn,pow_two])
  have hy (x y : V) : bill A f (Y x y) ≤ Fintype.card V * (w * ρ^2) := by
    have hn : (Fintype.card V:ℝ) * (w * ρ^2) = ∑ _ : V, w * ρ^2 := by simp
    rw [hn]
    refine charge (s:=A) (J:=univ) (Q:=fun z b => ∃ j ∈ (pair S y z).erase i,
        ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k}) (g:=fun _ => w*ρ^2) hf ?_
    intro z hz
    have hh : ∑ _ ∈ (pair S y z).erase i, w ≤ ρ :=
      (sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) i).trans (r.pair_le y z)
    rw [pow_two,←mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (mul_nonneg r.nn r.pos))
    rw [mul_sum]
    refine charge (s:=A) (J:=(pair S y z).erase i)
      (Q:=fun j b => ∃ k ∈ ((pair S z x).erase i).erase j, b = {i,j,k})
      (g:=fun _ => w*ρ*w) hf ?_
    intro j hj
    have hij := (mem_erase.mp hj).1.symm
    have hk : ∑ _ ∈ ((pair S z x).erase i).erase j, w ≤ ρ :=
      (sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) j).trans
        ((sum_erase_upper (f:=fun _ => w) (fun _ => r.nn) i).trans (r.pair_le z x))
    rw [mul_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (mul_nonneg r.nn r.nn))
    rw [mul_sum]
    refine charge (s:=A) (J:=((pair S z x).erase i).erase j)
      (Q:=fun k b => b = {i,j,k}) (g:=fun _ => w*w*w) hf ?_
    intro k hl
    obtain ⟨hkj,hki⟩ := mem_erase.mp hl
    have hn : i ∉ ({j,k}:Finset (S ↪ V)) := by simp [hij,(mem_erase.mp hki).1.symm]
    exact (charge_one (s:=A) hf {i,j,k}).trans (by
      rw [hf',card_insert_of_notMem hn,card_pair hkj.symm,pow_succ,pow_two])
  have he : ∑ b ∈ A, f b = bill A f (fun b => ∃ x ∈ E, ∃ y ∈ E, X x y b ∨ Y x y b) := by
    exact charge_full fun b hb => local_fault (mem_filter.mp hb).1 (mem_filter.mp hb).2
  have hc : ∑ b ∈ A, f b ≤ ∑ _ ∈ E, ∑ _ ∈ E, (w * ρ + Fintype.card V * (w * ρ^2)) := by
    rw [he]
    refine charge (s:=A) (J:=E) (Q:=fun x b => ∃ y ∈ E, X x y b ∨ Y x y b)
      (g:=fun _ => ∑ _ ∈ E, (w * ρ + Fintype.card V * (w * ρ^2))) hf ?_
    intro x _
    refine charge (s:=A) (J:=E) (Q:=fun y b => X x y b ∨ Y x y b)
      (g:=fun _ => w * ρ + Fintype.card V * (w * ρ^2)) hf ?_
    intro y _
    exact charge_or hf (hx x y) (hy x y)
  refine hc.trans ?_
  simp only [sum_const,nsmul_eq_mul,E,labels_card,fee,bern,ρ]
  exact le_of_eq (by ring)

end
end PL567.RandomBlock
end

section
/- P. Liu, Erdős 567, Lemma 3.2. For part (2), expose the blocks at one
   endpoint first, avoiding the greedy selection of distinct witnesses. -/

namespace PL567.RandomBlock
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V] {w μ : ℝ}
    {i : S ↪ V} {U W : Finset (S ↪ V)} {x y z : V}

def near (U : Finset (S ↪ V)) (x : V) : Finset V :=
  univ.filter fun y => ∃ i ∈ U, i ∈ pair S x y

lemma mem_near : y ∈ near U x ↔ ∃ i ∈ U, i ∈ pair S x y := by simp [near]

lemma near_shadow :
    y ∈ near U x ↔ (Shadow (fun i : U => i.val)).Adj x y := by
  constructor
  · intro h
    obtain ⟨i,hi,hp⟩ := mem_near.mp h
    obtain ⟨ne,hx,hy⟩ := (mem_pair S).mp hp
    obtain ⟨u,rfl⟩ := (mem_labels S).mp hx
    obtain ⟨v,rfl⟩ := (mem_labels S).mp hy
    exact ⟨⟨i,hi⟩,trivial,u,v,(show u ≠ v from fun e => ne (congrArg i e)),rfl,rfl⟩
  · rintro ⟨i,_,u,v,e,rfl,rfl⟩
    exact mem_near.mpr ⟨i.val,i.property,(mem_pair S).mpr
      ⟨i.val.injective.ne e.ne,(mem_labels S).mpr ⟨_,rfl⟩,(mem_labels S).mpr ⟨_,rfl⟩⟩⟩

lemma near_mono (h : U ⊆ W) : near U x ⊆ near W x := by
  intro z hz
  obtain ⟨i,hi,hp⟩ := mem_near.mp hz
  exact mem_near.mpr ⟨i,h hi,hp⟩

lemma near_restrict (h : contain S {x} ⊆ W) : near (U ∩ W) x = near U x := by
  refine Subset.antisymm (near_mono inter_subset_left) ?_
  intro z hz
  obtain ⟨i,hi,hp⟩ := mem_near.mp hz
  have hm := (mem_contain S).mpr (singleton_subset_iff.mpr ((mem_pair S).mp hp).2.1)
  exact mem_near.mpr ⟨i,mem_inter.mpr ⟨hi,h hm⟩,hp⟩

omit [Fintype V] in
lemma cover_card (L : Finset V) (B : Finset (S ↪ V)) (h : ∀ z ∈ L, ∃ i ∈ B, z ∈ labels S i) :
    L.card ≤ B.card * Fintype.card S := by
  have hs : L ⊆ B.biUnion (labels S) := fun z hz => mem_biUnion.mpr (h z hz)
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simp [labels_card]

lemma near_card : (near U x).card ≤ (U ∩ contain S {x}).card * Fintype.card S := by
  refine cover_card _ _ fun z hz => ?_
  obtain ⟨i,hi,hp⟩ := mem_near.mp hz
  obtain ⟨_,hx,hz⟩ := (mem_pair S).mp hp
  exact ⟨i,mem_inter.mpr ⟨hi,(mem_contain S).mpr (singleton_subset_iff.mpr hx)⟩,hz⟩

def hot (μ : ℝ) (x : V) (U : Finset (S ↪ V)) : Prop :=
  2 * μ ≤ ((U ∩ contain S {x}).card:ℝ)

lemma near_cold (hc : ¬hot μ x U) :
    ((near U x).card:ℝ) ≤ 2 * μ * Fintype.card S := by
  refine le_trans (Nat.cast_le.mpr near_card) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (not_le.mp hc).le (Nat.cast_nonneg _)

lemma Rates.hot_pr (r : Rates S V w μ) (x : V) :
    pr (trials S V) (bern S V w) (hot μ x) ≤ Real.exp (-(2*μ)/8) :=
  pr_twice r.valid (subset_univ (contain S {x})) (le_of_eq (congrArg (2 * ·) (r.point x)))

lemma Rates.hot_cond (r : Rates S V w μ) (x : V) :
    cond (trials S V) (bern S V w) (bad S V) (hot μ x) ≤ Real.exp (-(2*μ)/8) :=
  cond_twice r.valid (bad S V) (subset_univ (contain S {x})) (le_of_eq (congrArg (2 * ·) (r.point x)))

def reach (x y : V) (U : Finset (S ↪ V)) : Finset (S ↪ V) :=
  univ.filter fun i => i ∉ contain S {x} ∧ ∃ z ∈ near U x, i ∈ pair S z y

lemma mem_reach : i ∈ reach x y U ↔ i ∉ contain S {x} ∧ ∃ z ∈ near U x, i ∈ pair S z y := by
  simp [reach]

lemma reach_mono (x y : V) : Monotone (reach (S:=S) x y) := by
  intro U W h i hi
  obtain ⟨he,z,hz,hp⟩ := mem_reach.mp hi
  exact mem_reach.mpr ⟨he,z,near_mono h hz,hp⟩

lemma reach_restrict : reach x y (U ∩ contain S {x}) = reach x y U := by
  simp only [reach,near_restrict (Subset.refl (contain S {x}))]

lemma bill_mem {α : Type} [DecidableEq α] {f : α → ℝ} (hf : ∀ i, 0 ≤ f i)
    (B C : Finset α) : bill B f (fun i => i ∈ C) ≤ ∑ i ∈ C, f i := by
  unfold bill
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf i)
  intro i hi
  simp only [mem_filter] at hi
  exact hi.2

lemma Rates.reach_mass (r : Rates S V w μ) (U : Finset (S ↪ V)) (x y : V) :
    ∑ i ∈ reach x y U, bern S V w i ≤
      (near U x).card * rho (Fintype.card S) (Fintype.card V) μ := by
  let A := reach x y U
  let f := bern S V w
  have hs : ∑ i ∈ A, f i = bill A f (fun i => ∃ z ∈ near U x, i ∈ pair S z y) :=
    charge_full fun i hi => (mem_reach.mp hi).2
  refine hs.le.trans ?_
  have hsum : ∑ _ ∈ near U x, rho (Fintype.card S) (Fintype.card V) μ =
      (near U x).card * rho (Fintype.card S) (Fintype.card V) μ := by simp
  rw [←hsum]
  refine charge (s:=A) (J:=near U x) (Q:=fun z i => i ∈ pair S z y)
    (g:=fun _ => rho (Fintype.card S) (Fintype.card V) μ) (fun _ => r.nn) ?_
  intro z hz
  exact (bill_mem (f:=f) (fun _ => r.nn) A (pair S z y)).trans (r.pair_le z y)

def crowded (x y : V) (U : Finset (S ↪ V)) : Prop :=
  (Fintype.card S:ℝ) ≤ ((U ∩ reach x y U).card:ℝ)

theorem Rates.crowded_prob (r : Rates S V w μ)
    (h : 4 * (2 * μ * Fintype.card S) * rho (Fintype.card S) (Fintype.card V) μ ≤
      Fintype.card S) (x y : V) :
    cond (trials S V) (bern S V w) (bad S V) (crowded x y) ≤
      Real.exp (-(2*μ)/8) + Real.exp (-(Fintype.card S:ℝ)/2) := by
  have ha := cond_adaptive r.valid (trials S V) (contain S {x}) (bad S V) (reach_mono x y)
    (hot μ x) (y:=Fintype.card S)
    (fun _ _ => disjoint_left.mpr fun _ he hi => (mem_reach.mp hi).1 he)
    (fun _ _ => subset_univ _) (by
      intro U hc
      rw [reach_restrict]
      rw [mul_assoc] at h
      refine le_trans ?_ h
      exact mul_le_mul_of_nonneg_left ((r.reach_mass U x y).trans
        (mul_le_mul_of_nonneg_right (near_cold hc) r.pos)) (by norm_num))
  simp only [reach_restrict] at ha
  exact ha.trans (add_le_add (r.hot_pr x) (le_refl _))

lemma mem_star : i ∈ contain S {x} ↔ x ∈ labels S i := by simp [mem_contain]

lemma near_swap : y ∈ near U x ↔ x ∈ near U y := by
  rw [near_shadow,near_shadow]
  exact ⟨Adj.symm,Adj.symm⟩

lemma common_card (hc : Clean (fun i : U => i.val)) (hxy : x ≠ y) (hcrowd : ¬ crowded x y U) :
    (near U x ∩ near U y).card ≤ (Fintype.card S)^2 := by
  by_cases e : y ∈ near U x
  · obtain ⟨i,hi,hp⟩ := mem_near.mp e
    obtain ⟨_,hx,hy⟩ := (mem_pair S).mp hp
    have hs : near U x ∩ near U y ⊆ labels S i := by
      intro z hz
      let j : U := ⟨i,hi⟩
      have hix : Inside (fun k : U => k.val) j x := (mem_labels S).mp hx
      have hiy : Inside (fun k : U => k.val) j y := (mem_labels S).mp hy
      have hz' := hc.join hxy hix hiy (near_shadow.mp (mem_inter.mp hz).1) (near_shadow.mp (mem_inter.mp hz).2)
      exact (mem_labels S).mpr hz'
    exact (card_le_card hs).trans ((labels_card S i).le.trans (Nat.le_self_pow (by decide) _))
  · have hlt : (U ∩ reach x y U).card < Fintype.card S := by
      exact_mod_cast (not_le.mp hcrowd)
    rw [pow_two]
    refine le_trans ?_ (Nat.mul_le_mul_right _ hlt.le)
    refine cover_card _ _ fun z hz => ?_
    obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
    obtain ⟨i,hi,hp⟩ := mem_near.mp (near_swap.mp hzy)
    obtain ⟨_,hz',hy⟩ := (mem_pair S).mp hp
    have hn : i ∉ contain S {x} := fun h => e (mem_near.mpr
      ⟨i,hi,(mem_pair S).mpr ⟨hxy,mem_star.mp h,hy⟩⟩)
    exact ⟨i,mem_inter.mpr ⟨hi,mem_reach.mpr ⟨hn,z,hzx,hp⟩⟩,hz'⟩

def stars (S : Type) [Fintype S] (x y : V) := contain S {x} ∪ contain S {y}

def bridge (x y : V) (U : Finset (S ↪ V)) : Finset (S ↪ V) :=
  univ.filter fun i => i ∉ stars S x y ∧
    ∃ z ∈ near U x, ∃ t ∈ near U y, i ∈ pair S z t

lemma mem_bridge : i ∈ bridge x y U ↔ i ∉ stars S x y ∧
    ∃ z ∈ near U x, ∃ t ∈ near U y, i ∈ pair S z t := by simp [bridge]

lemma bridge_mono (x y : V) : Monotone (bridge (S:=S) x y) := by
  intro U W h i hi
  obtain ⟨he,z,hz,t,ht,hp⟩ := mem_bridge.mp hi
  exact mem_bridge.mpr ⟨he,z,near_mono h hz,t,near_mono h ht,hp⟩

lemma bridge_restrict : bridge x y (U ∩ stars S x y) = bridge x y U := by
  ext i
  simp only [mem_bridge,stars,near_restrict (subset_union_left (s₁:=contain S {x}) (s₂:=contain S {y})),
    near_restrict (subset_union_right (s₁:=contain S {x}) (s₂:=contain S {y}))]

lemma Rates.bridge_mass (r : Rates S V w μ) (U : Finset (S ↪ V)) (x y : V) :
    ∑ i ∈ bridge x y U, bern S V w i ≤
      (near U x).card * ((near U y).card * rho (Fintype.card S) (Fintype.card V) μ) := by
  let A := bridge x y U
  let f := bern S V w
  let ρ := rho (Fintype.card S) (Fintype.card V) μ
  have hs : ∑ i ∈ A, f i = bill A f
      (fun i => ∃ z ∈ near U x, ∃ t ∈ near U y, i ∈ pair S z t) :=
    charge_full fun i hi => (mem_bridge.mp hi).2
  refine hs.le.trans ?_
  have hsum : ∑ _ ∈ near U x, ∑ _ ∈ near U y, ρ =
      (near U x).card * ((near U y).card * rho (Fintype.card S) (Fintype.card V) μ) := by simp [ρ]
  rw [←hsum]
  refine charge (s:=A) (J:=near U x) (Q:=fun z i => ∃ t ∈ near U y, i ∈ pair S z t)
    (g:=fun _ => ∑ _ ∈ near U y, ρ) (fun _ => r.nn) ?_
  intro z _
  refine charge (s:=A) (J:=near U y) (Q:=fun t i => i ∈ pair S z t)
    (g:=fun _ => ρ) (fun _ => r.nn) ?_
  intro t _
  exact (bill_mem (f:=f) (fun _ => r.nn) A (pair S z t)).trans (r.pair_le z t)

def heavy (B : ℝ) (x y : V) (U : Finset (S ↪ V)) : Prop :=
  B ≤ ((U ∩ bridge x y U).card:ℝ)

theorem Rates.heavy_prob (r : Rates S V w μ) {B : ℝ}
    (h : 4 * ((2 * μ * Fintype.card S)^2 * rho (Fintype.card S) (Fintype.card V) μ) ≤ B)
    (x y : V) :
    cond (trials S V) (bern S V w) (bad S V) (heavy B x y) ≤
      (Real.exp (-(2*μ)/8) + Real.exp (-(2*μ)/8)) + Real.exp (-B/2) := by
  have ha := cond_adaptive r.valid (trials S V) (stars S x y) (bad S V) (bridge_mono x y)
    (fun U => hot μ x U ∨ hot μ y U) (y:=B)
    (fun _ _ => disjoint_left.mpr fun _ he hi => (mem_bridge.mp hi).1 he)
    (fun _ _ => subset_univ _) (by
      intro U hc
      have hx := near_cold (not_or.mp hc).1
      have hy := near_cold (not_or.mp hc).2
      rw [bridge_restrict]
      rw [pow_two,mul_assoc (2*μ*Fintype.card S)] at h
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left ((r.bridge_mass U x y).trans ?_) (by norm_num)
      exact mul_le_mul hx (mul_le_mul_of_nonneg_right hy r.pos)
        (mul_nonneg (Nat.cast_nonneg _) r.pos) ((Nat.cast_nonneg _).trans hx))
  simp only [bridge_restrict] at ha
  exact ha.trans (add_le_add ((pr_or r.valid (trials S V) (hot μ x) (hot μ y)).trans
    (add_le_add (r.hot_pr x) (r.hot_pr y))) (le_refl _))

def crossing (U : Finset (S ↪ V)) (x y : V) : Finset V :=
  (near U x).filter fun z => ∃ a ∈ near U y, a ∈ near U z

lemma pair_unique (hc : Clean (fun i : U => i.val)) (x y : V) :
    (U ∩ pair S x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hp⟩ := mem_inter.mp hi
  obtain ⟨hj,hq⟩ := mem_inter.mp hj
  obtain ⟨ne,hix,hiy⟩ := (mem_pair S).mp hp
  obtain ⟨_,hjx,hjy⟩ := (mem_pair S).mp hq
  have u : Inside (fun k : U => k.val) ⟨i,hi⟩ x := (mem_labels S).mp hix
  have v : Inside (fun k : U => k.val) ⟨j,hj⟩ x := (mem_labels S).mp hjx
  exact congrArg Subtype.val (hc.single ne u ((mem_labels S).mp hiy) v ((mem_labels S).mp hjy))

lemma crossing_card (hc : Clean (fun i : U => i.val)) (hxy : x ≠ y)
    (hne : y ∉ near U x) (hco : ¬ crowded x y U) :
    (crossing U x y).card ≤ ((U ∩ bridge x y U).card + (Fintype.card S)^2) *
      Fintype.card S + (Fintype.card S)^2 := by
  let C := near U x ∩ near U y
  let B := C.biUnion fun a => U ∩ pair S x a
  let E := (U ∩ bridge x y U) ∪ B
  have hc' : C.card ≤ (Fintype.card S)^2 := common_card hc hxy hco
  have hb : B.card ≤ (Fintype.card S)^2 := by
    refine (card_biUnion_le).trans ?_
    exact (sum_le_sum (s:=C) (fun a _ => pair_unique hc x a)).trans (by simpa using hc')
  have he : E.card ≤ (U ∩ bridge x y U).card + (Fintype.card S)^2 :=
    (card_union_le _ _).trans (Nat.add_le_add_left hb _)
  have hl : crossing U x y ⊆ E.biUnion (labels S) ∪ C := by
    intro z hz
    obtain ⟨hzx,a,hay,haz⟩ := mem_filter.mp hz
    obtain ⟨i,hi,hp⟩ := mem_near.mp haz
    obtain ⟨_,hiz,hia⟩ := (mem_pair S).mp hp
    by_cases hx : x ∈ labels S i
    · have ne : x ≠ a := fun e => hne (near_swap.mpr (e.symm ▸ hay))
      have hpa := (mem_pair S).mpr ⟨ne,hx,hia⟩
      have hax := mem_near.mpr ⟨i,hi,hpa⟩
      have hiB : i ∈ B := mem_biUnion.mpr ⟨a,mem_inter.mpr ⟨hax,hay⟩,mem_inter.mpr ⟨hi,hpa⟩⟩
      exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i,mem_union.mpr (.inr hiB),hiz⟩))
    by_cases hy : y ∈ labels S i
    · have ne : y ≠ z := fun e => hne (e.symm ▸ hzx)
      have hzy := mem_near.mpr ⟨i,hi,(mem_pair S).mpr ⟨ne,hy,hiz⟩⟩
      exact mem_union.mpr (.inr (mem_inter.mpr ⟨hzx,hzy⟩))
    have hn : i ∉ stars S x y := by simp [stars,mem_star,hx,hy]
    have hi' : i ∈ bridge x y U := mem_bridge.mpr ⟨hn,z,hzx,a,hay,hp⟩
    exact mem_union.mpr (.inl (mem_biUnion.mpr
      ⟨i,mem_union.mpr (.inl (mem_inter.mpr ⟨hi,hi'⟩)),hiz⟩))
  refine (card_le_card hl).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ hc'))
  refine card_biUnion_le.trans ?_
  simpa [labels_card] using Nat.mul_le_mul_right (Fintype.card S) he

structure Sound (U : Finset (S ↪ V)) (μ B : ℝ) : Prop where
  block : Clean (fun i : U => i.val)
  occurrences : ∀ x : V, ((U ∩ contain S {x}).card:ℝ) ≤ 2 * μ
  degree : ∀ x : V, ((near U x).card:ℝ) ≤ 2 * μ * Fintype.card S
  common : ∀ x y : V, x ≠ y → (near U x ∩ near U y).card ≤ (Fintype.card S)^2
  boundary : ∀ x y : V, x ≠ y → y ∉ near U x →
    ((crossing U x y).card : ℝ) ≤
      (B + (Fintype.card S:ℝ)^2) * Fintype.card S + (Fintype.card S:ℝ)^2

def fails (μ B : ℝ) (xy : V × V) (U : Finset (S ↪ V)) : Prop :=
  hot μ xy.1 U ∨ crowded xy.1 xy.2 U ∨ heavy B xy.1 xy.2 U

theorem sound_of_no_failure {B : ℝ} (hu : avoid (bad S V) U)
    (h : ∀ xy : V × V, ¬ fails μ B xy U) : Sound U μ B := by
  have hc := clean S U hu
  have cold (x : V) : ¬ hot μ x U := fun hx => h (x,x) (.inl hx)
  have co (x y : V) : ¬ crowded x y U := fun hx => h (x,y) (.inr (.inl hx))
  have lt (x y : V) : ¬ heavy B x y U := fun hx => h (x,y) (.inr (.inr hx))
  refine ⟨hc,fun x => (not_le.mp (cold x)).le,fun x => near_cold (cold x),
    fun x y hxy => common_card hc hxy (co x y),?_⟩
  intro x y hxy hne
  have he := Nat.cast_le (α:=ℝ) |>.mpr (crossing_card hc hxy hne (co x y))
  push_cast at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add ((not_le.mp (lt x y)).le) (le_refl _)) (Nat.cast_nonneg _)) (le_refl _))

lemma cond_or (hp : Valid (bern S V w)) (A B : Finset (S ↪ V) → Prop) :
    cond (trials S V) (bern S V w) (bad S V) (fun t => A t ∨ B t) ≤
      cond (trials S V) (bern S V w) (bad S V) A + cond (trials S V) (bern S V w) (bad S V) B := by
  unfold cond
  rw [←add_div]
  refine div_le_div_of_nonneg_right ?_ (pr_nn hp _ _)
  exact (pr_mono hp (fun t _ => (or_and_right).mp)).trans (pr_or hp _ _ _)

def risk (q : ℕ) (μ B : ℝ) :=
  Real.exp (-(2*μ)/8) + ((Real.exp (-(2*μ)/8) + Real.exp (-(q:ℝ)/2)) +
    ((Real.exp (-(2*μ)/8) + Real.exp (-(2*μ)/8)) + Real.exp (-B/2)))

theorem Rates.failure_one (r : Rates S V w μ) {B : ℝ}
    (h₂ : 4 * (2 * μ * Fintype.card S) * rho (Fintype.card S) (Fintype.card V) μ ≤
      Fintype.card S)
    (h₃ : 4 * ((2 * μ * Fintype.card S)^2 * rho (Fintype.card S) (Fintype.card V) μ) ≤ B)
    (xy : V × V) :
    cond (trials S V) (bern S V w) (bad S V) (fails μ B xy) ≤ risk (Fintype.card S) μ B :=
  (cond_or r.valid (hot μ xy.1) (fun U => crowded xy.1 xy.2 U ∨ heavy B xy.1 xy.2 U)).trans
    (add_le_add (r.hot_cond xy.1) ((cond_or r.valid _ _).trans
      (add_le_add (r.crowded_prob h₂ xy.1 xy.2) (r.heavy_prob h₃ xy.1 xy.2))))

theorem Rates.failure (r : Rates S V w μ) {B : ℝ}
    (h₂ : 4 * (2 * μ * Fintype.card S) * rho (Fintype.card S) (Fintype.card V) μ ≤
      Fintype.card S)
    (h₃ : 4 * ((2 * μ * Fintype.card S)^2 * rho (Fintype.card S) (Fintype.card V) μ) ≤ B) :
    cond (trials S V) (bern S V w) (bad S V) (fun U => ¬ Sound U μ B) ≤
      (Fintype.card V:ℝ)^2 * risk (Fintype.card S) μ B := by
  refine le_trans ?_ ((cond_union r.valid (trials S V) (bad S V) univ (fails μ B)).trans ?_)
  · unfold cond
    refine div_le_div_of_nonneg_right (pr_mono r.valid ?_) (pr_nn r.valid _ _)
    intro U _ hU
    refine ⟨?_,hU.2⟩
    by_contra hn
    exact hU.1 (sound_of_no_failure hU.2 (fun xy hu => hn ⟨xy,mem_univ _,hu⟩))
  · refine (sum_le_sum (fun xy _ => r.failure_one h₂ h₃ xy)).trans ?_
    simp [Fintype.card_prod,pow_two]

end
end PL567.RandomBlock
end

section
/- P. Liu, Erdős 567, §§3.1–3.3. Numerical hypotheses for the block
   estimates. We take q ≥ 4 and 2 ≤ D ≤ q, where D is the minimum seed degree. -/

namespace PL567.RandomBlock
open Finset SimpleGraph Filter
open scoped Classical Topology
noncomputable section
open Scale

def mu (q D : ℕ) := d q / D
def cut (q : ℕ) := d q / (q:ℝ)^19
def eps (q : ℕ) := 6 * ((q:ℝ)^1200 * Real.exp (-(1/4) * q))

lemma eps_zero : Tendsto eps atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1200:ℝ) (1/4) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have g := h.const_mul (6:ℝ)
  rw [mul_zero] at g
  refine g.congr' ?_
  filter_upwards with q
  change 6 * ((q:ℝ)^(1200:ℝ) * Real.exp (-(1/4) * q)) = eps q
  rw [eps,Real.rpow_ofNat]

structure Size (q D : ℕ) : Prop where
  seed : 4 ≤ q
  degree : 2 ≤ D
  max : D ≤ q

namespace Size
variable {q D : ℕ} (h : Size q D)
include h

lemma q4 : (4:ℝ) ≤ q := by exact_mod_cast h.seed
lemma pos : (0:ℝ) < q := by linarith only [h.q4]
lemma q1 : (1:ℝ) ≤ q := by linarith only [h.q4]
lemma qn : q ≤ n q := by
  have hp : 0 < q := by have := h.seed; omega
  exact Nat.le_self_pow (by decide : 600 ≠ 0) _
lemma np : (0:ℝ) < n q := by
  exact h.pos.trans_le (Nat.cast_le.mpr h.qn)
lemma dlarge : (q:ℝ)^21 ≤ d q := by
  unfold d
  rw [←Real.rpow_natCast _ 21]
  apply Real.rpow_le_rpow_of_exponent_le h.q1
  norm_num
lemma cutlarge : (q:ℝ)^2 ≤ cut q := by
  unfold cut
  rw [le_div_iff₀ (pow_pos h.pos _),←pow_add]
  exact h.dlarge
lemma qcut : (q:ℝ) ≤ cut q :=
  (le_self_pow₀ h.q1 (by decide : (2:ℕ) ≠ 0)).trans h.cutlarge
lemma qmu : (q:ℝ) ≤ mu q D := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast h.degree
  rw [mu,le_div_iff₀ (by linarith)]
  calc
    _ ≤ (q:ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.max) h.pos.le
    _ ≤ _ := (pow_le_pow_right₀ h.q1 (by decide : 2 ≤ 21)).trans h.dlarge
lemma mean : 1 ≤ mu q D := h.q1.trans h.qmu
lemma deg : 2 * mu q D * q ≤ D0 q := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast h.degree
  have hd' : 0 ≤ d q := (pow_pos h.pos _).le.trans h.dlarge
  rw [D0,mul_comm (q:ℝ),mu,←mul_div_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hd hd')) h.pos.le
lemma oneD : 1 ≤ D0 q := by
  have h' := mul_le_mul (show (1:ℝ) ≤ 2 * mu q D by linarith only [h.mean]) h.q1
    zero_le_one (by linarith only [h.mean])
  simpa using h'.trans h.deg
lemma rho_cap : rho q (n q) (mu q D) ≤ D0 q / n q := by
  have hm := zero_le_one.trans h.mean
  refine (rho_le (by have := h.seed; omega) h.qn hm).trans ?_
  exact div_le_div_of_nonneg_right (le_trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) h.pos.le) h.deg) h.np.le
lemma rpos : 0 ≤ rho q (n q) (mu q D) :=
  rho_nonneg (by have := h.seed; omega) h.qn (zero_le_one.trans h.mean)
lemma collision21 : D0 q * rho q (n q) (mu q D) ≤ 1 / (q:ℝ)^21 := by
  refine (mul_le_mul_of_nonneg_left h.rho_cap (zero_le_one.trans h.oneD)).trans ?_
  rw [←mul_div_assoc,←pow_two,collision (by have := h.seed; omega),one_div,
      ←Real.rpow_natCast _ 21,←Real.rpow_neg h.pos.le]
  exact Real.rpow_le_rpow_of_exponent_le h.q1 (by norm_num)
lemma rho21 : rho q (n q) (mu q D) ≤ 1 / (q:ℝ)^21 :=
  (le_mul_of_one_le_left h.rpos h.oneD).trans h.collision21
lemma fee32 : fee q (n q) (rho q (n q) (mu q D)) ≤ 1/32 := by
  have hnr : n q * rho q (n q) (mu q D) ≤ D0 q := by
    rw [mul_comm]; exact (le_div_iff₀ h.np).mp h.rho_cap
  have hs : (n q:ℝ)*rho q (n q) (mu q D)^2 ≤ 1 / (q:ℝ)^21 := by
    rw [pow_two,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hnr h.rpos).trans h.collision21
  unfold fee
  refine (mul_le_mul_of_nonneg_left (add_le_add h.rho21 hs) (sq_nonneg _)).trans ?_
  rw [←add_div,←mul_div_assoc,div_le_div_iff₀ (pow_pos h.pos _) (by norm_num)]
  have h3 : (64:ℝ) ≤ (q:ℝ)^19 := by
    have h4 := h.q4
    exact le_trans (by norm_num : (64:ℝ) ≤ 4^3)
      ((pow_le_pow_left₀ (by norm_num) h4 3).trans (pow_le_pow_right₀ h.q1 (by decide : 3 ≤ 19)))
  rw [show 21 = 2+19 by decide,pow_add]
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg (q:ℝ))]

lemma crowd : 4 * (2 * mu q D * q) * rho q (n q) (mu q D) ≤ q := by
  have hd : 1 / (q:ℝ)^21 ≤ 1 := one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h.q1) |>.trans (by norm_num)
  rw [mul_assoc]
  have h' := (mul_le_mul_of_nonneg_right h.deg h.rpos).trans (h.collision21.trans hd)
  linarith only [h.q4,h']

lemma heavy : 4 * ((2 * mu q D * q)^2 * rho q (n q) (mu q D)) ≤ cut q := by
  have hd : 0 ≤ d q := (pow_pos h.pos _).le.trans h.dlarge
  have hu : 0 ≤ 2 * mu q D * q :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans h.mean)) h.pos.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hu h.deg 2) h.rpos) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [pow_two,mul_assoc (D0 q)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.collision21
    (zero_le_one.trans h.oneD)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [D0,cut,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (pow_pos h.pos _) (pow_pos h.pos _)]
  rw [show 21 = 19+2 by decide,pow_add,pow_two]
  linarith only [mul_le_mul_of_nonneg_right h.q4
    (mul_nonneg (mul_nonneg hd h.pos.le) (pow_pos h.pos 19).le)]

lemma transfer :
    (cut q + (q:ℝ)^2) * q + (q:ℝ)^2 ≤ d q / (q:ℝ)^17 := by
  have he : d q / (q:ℝ)^17 = cut q * (q:ℝ)^2 := by
    rw [cut,show 19 = 17+2 by decide,pow_add]
    field_simp [h.pos.ne']
  rw [he,pow_two]
  have hz : 0 ≤ cut q := h.pos.le.trans h.qcut
  linarith only [h.cutlarge,mul_le_mul_of_nonneg_right h.cutlarge h.pos.le,
    mul_le_mul_of_nonneg_left h.q4 (mul_nonneg hz h.pos.le),
    mul_le_mul_of_nonneg_left h.q1 hz,mul_nonneg hz h.pos.le]

lemma errors : (n q:ℝ)^2 * risk q (mu q D) (cut q) ≤ eps q := by
  have hx : Real.exp (-(2*mu q D)/8) ≤ Real.exp (-(1/4)*(q:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [h.qmu])
  have hy : Real.exp (-(q:ℝ)/2) ≤ Real.exp (-(1/4)*(q:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [h.pos])
  have hz : Real.exp (-cut q/2) ≤ Real.exp (-(1/4)*(q:ℝ)) :=
    Real.exp_le_exp.mpr (by linarith only [h.qcut,h.pos])
  unfold n eps risk
  rw [Nat.cast_pow,←pow_mul,mul_left_comm (6:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hx,hy,hz]) (by positivity)
end Size

variable {S V : Type} [Fintype S] [Fintype V] {q D : ℕ}

theorem Size.rates (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    Rates S V (intensity S V (mu q D)) (mu q D) := by
  have hq : 2 ≤ Fintype.card S := hS.symm ▸ (show 2 ≤ q by have := h.seed; omega)
  have hn : Fintype.card S ≤ Fintype.card V := by rw [hS,hV]; exact h.qn
  have hm := zero_le_one.trans h.mean
  refine ⟨hq,hn,?_,h.mean,calibrated S hq hn _,?_⟩
  · unfold intensity
    positivity
  · rw [hS,hV]
    exact h.rho21.trans ((div_le_iff₀ (pow_pos h.pos _)).mpr
      (by rw [one_mul]; exact one_le_pow₀ h.q1))

def prob (S V : Type) [Fintype S] [Fintype V] (q D : ℕ) :=
  bern S V (intensity S V (mu q D))

theorem Size.budget (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    Budget (trials S V) (prob S V q D) (bad S V)
      (fee q (n q) (rho q (n q) (mu q D))) := by
  have hh := (h.rates hS hV).budget
  rw [hS,hV] at hh
  exact hh

def Good (q D : ℕ) (U : Finset (S ↪ V)) : Prop :=
  Sound U (mu q D) (cut q)

theorem Size.fail (h : Size q D) (hS : Fintype.card S = q) (hV : Fintype.card V = n q) :
    cond (trials S V) (prob S V q D) (bad S V) (fun U => ¬ Good q D U) ≤ eps q := by
  have hh := (h.rates hS hV).failure (B:=cut q)
    (by rw [hS,hV]; exact h.crowd) (by rw [hS,hV]; exact h.heavy)
  rw [hS,hV] at hh
  exact hh.trans h.errors

variable {U : Finset (S ↪ V)}

abbrev shadowOf (U : Finset (S ↪ V)) := Shadow (fun i : U => i.val)

theorem Good.degree_bound (g : Good q D U) (h : Size q D) (hS : Fintype.card S = q) (z : V) :
    ((univ.filter ((shadowOf U).Adj z)).card:ℝ) ≤ D0 q := by
  have he : univ.filter ((shadowOf U).Adj z) = near U z := by ext; simp [near_shadow,shadowOf]
  rw [he]
  exact (Sound.degree g z).trans (by rw [hS];exact h.deg)

theorem Good.common_bound (g : Good q D U) (hS : Fintype.card S = q) {x y : V} (hne : x ≠ y) :
    (univ.filter fun z => (shadowOf U).Adj x z ∧ (shadowOf U).Adj y z).card ≤ q^2 := by
  have he : (univ.filter fun z => (shadowOf U).Adj x z ∧ (shadowOf U).Adj y z) =
      near U x ∩ near U y := by ext; simp [near_shadow,shadowOf]
  rw [he]
  exact (Sound.common g x y hne).trans (by rw [hS])

theorem Good.transfer (g : Good q D U) (h : Size q D) (hS : Fintype.card S = q) {x y : V}
    (hne : x ≠ y) (ha : ¬ (shadowOf U).Adj x y) :
    ((univ.filter fun z => (shadowOf U).Adj x z ∧ EE (shadowOf U) z y).card:ℝ) ≤
      d q / (q:ℝ)^17 := by
  have he : (univ.filter fun z => (shadowOf U).Adj x z ∧ EE (shadowOf U) z y) =
      crossing U x y := by ext; simp [crossing,near_shadow,shadowOf,EE,and_comm]
  rw [he]
  exact (Sound.boundary g x y hne (mt near_shadow.mp ha)).trans (by rw [hS];exact h.transfer)

end
end PL567.RandomBlock
end

section
/- Erdős 567, section 3.4. A repeated injection containing d *distinct*
intermediate labels and at least one endpoint costs at most k·ρ^d.
Thus endpoint repetitions and sharing injections between paths are harmless.
The number of set partitions is absorbed in a fixed constant. -/
open Finset
open scoped Classical
namespace PL567.RandomBlock
noncomputable section

variable {S V : Type} [Fintype S] [Fintype V] {k r : ℕ} {w μ : ℝ}

def Tie (t : Finset (S ↪ V)) (x y z : V) : Prop :=
  ∃ e ∈ t, ∃ e' ∈ t, e ≠ e' ∧
    x ∈ labels S e ∧ z ∈ labels S e ∧ y ∈ labels S e' ∧ z ∈ labels S e'

abbrev Half (r : ℕ) := Fin r × Bool

def slot (a : Half r → Half r) (i : Half r) :=
  univ.filter fun j => a j = i

def hit (S : Type) [Fintype S] (f : Fin k → V) (g : Fin r → V)
    (a : Half r → Half r) (i : Half r) : Finset (Finset (S ↪ V)) :=
  if (slot a i).Nonempty then
    (univ.biUnion fun x => contain S (insert (f x) ((slot a i).image (fun j => g j.1)))).image
       (fun e => {e})
  else {∅}

def Separate (a : Half r → Half r) : Prop := ∀ j, a (j,false) ≠ a (j,true)

theorem tie_witness {t : Finset (S ↪ V)} {f : Fin k → V} {g : Fin r → V}
    (h : ∀ j, ∃ u v, Tie t (f u) (f v) (g j)) :
    ∃ a, Separate a ∧ Joint (hit S f g a) t := by
  unfold Tie at h
  choose u v e he d hd ne h₁ h₂ h₃ h₄ using h
  let b : Half r → (S ↪ V) := fun j => if j.2 then d j.1 else e j.1
  have hb (j : Half r) : b j ∈ t ∧ g j.1 ∈ labels S (b j) ∧ ∃ x, f x ∈ labels S (b j) := by
    rcases j with ⟨j,(_|_)⟩
    · exact ⟨he j,h₂ j,u j,h₁ j⟩
    · exact ⟨hd j,h₄ j,v j,h₃ j⟩
  have hs (j : Half r) : ∃ i, b i = b j := ⟨j,rfl⟩
  let a : Half r → Half r := fun j => Classical.choose (show ∃ i, b i = b j from hs j)
  have ha (j : Half r) : b (a j) = b j := Classical.choose_spec (hs j)
  have same {j l : Half r} (eq : b j = b l) : a j = a l := by
    unfold a
    generalize_proofs p q
    revert p q
    rw [eq]
    intros; rfl
  have eq {i j : Half r} (hj : j ∈ slot a i) : b i = b j := by
    rw [← (mem_filter.mp hj).2]; exact ha j
  refine ⟨a,fun j e' => ne j ((ha (j,false)).symm.trans
      ((congrArg b e').trans (ha (j,true)))),fun i => if (slot a i).Nonempty then {b i} else ∅,?_,?_,?_⟩
  · intro i
    dsimp only
    by_cases hi : (slot a i).Nonempty
    · rw [hit,ite_eq_left hi,ite_eq_left hi]
      obtain ⟨x,hx⟩ := (hb i).2.2
      refine mem_image_of_mem _ (mem_biUnion.mpr ⟨x,mem_univ _,(mem_contain S).mpr
        (insert_subset hx ?_)⟩)
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [eq hj]
      exact (hb j).2.1
    · simp [hit,hi]
  · intro i j nij
    dsimp only
    by_cases hi : (slot a i).Nonempty
    · by_cases hj : (slot a j).Nonempty
      · rw [ite_eq_left hi,ite_eq_left hj]
        apply disjoint_singleton.mpr
        intro heq
        obtain ⟨x,hx⟩ := hi
        obtain ⟨y,hy⟩ := hj
        exact nij (((mem_filter.mp hx).2).symm.trans
          ((same ((eq hx).symm.trans (heq.trans (eq hy)))).trans (mem_filter.mp hy).2))
      · simp [hj]
    · simp [hi]
  · intro i
    dsimp only
    split
    · exact singleton_subset_iff.mpr (hb i).1
    · exact empty_subset _

omit [Fintype V] in
theorem slot_card {a : Half r → Half r} (sep : Separate a) (i : Half r) {g : Fin r → V}
    (inj : Function.Injective g) :
    ((slot a i).image (fun j => g j.1)).card = (slot a i).card := by
  apply card_image_of_injOn
  rintro ⟨u,x⟩ hu ⟨v,y⟩ hv eq
  have h : u = v := inj eq
  subst v
  have aeq := ((mem_filter.mp hu).2).trans ((mem_filter.mp hv).2).symm
  cases x <;> cases y
  · rfl
  · exact (sep _ aeq).elim
  · exact (sep _ aeq.symm).elim
  · rfl

theorem hit_bound (hq : 2 ≤ Fintype.card S) (hn : Fintype.card S ≤ Fintype.card V)
    (hw : 0 ≤ w) (hm : 1 ≤ μ) (hμ : ∀ x : V, mass S w {x} ≤ μ)
    {f : Fin k → V} {g : Fin r → V} (inj : Function.Injective g) (out : ∀ i j, f i ≠ g j)
    {a : Half r → Half r} (sep : Separate a) (i : Half r) :
    ∑ c ∈ hit S f g a i, cost univ (fun _ => w) c ≤
      (k+1:ℝ) * rho (Fintype.card S) (Fintype.card V) μ ^ (slot a i).card := by
  unfold hit
  split
  · next hi =>
      let Y := (slot a i).image (fun j => g j.1)
      let F := fun x => contain S (insert (f x) Y)
      let U := univ.biUnion F
      have inj' : Function.Injective (fun e : S ↪ V => ({e} : Finset (S ↪ V))) :=
        fun _ _ e => singleton_inj.mp e
      rw [sum_image inj'.injOn]
      have cost' (e : S ↪ V) : cost univ (fun _ => w) {e} = w := by
        rw [cost_prod (subset_univ _),prod_singleton]
      simp_rw [cost']
      have le : (U.card:ℝ) * w ≤ ∑ x, mass S w (insert (f x) Y) := by
        simp_rw [mass_card,← sum_mul]
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast (show U.card ≤ ∑ x, (F x).card from card_biUnion_le)
      rw [sum_const,nsmul_eq_mul]
      refine le.trans ?_
      have up (x : Fin k) : mass S w (insert (f x) Y) ≤
          rho (Fintype.card S) (Fintype.card V) μ ^ (slot a i).card := by
        rw [← slot_card sep i inj]
        refine mass_many S hw hq hn hm (hμ _) (hi.image _) ?_
        intro h
        obtain ⟨j,_,e⟩ := mem_image.mp h
        exact out x j.1 e.symm
      refine (sum_le_sum (fun x _ => up x)).trans ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (rho_nonneg hq hn (by linarith)) _)
  · next h =>
      have ee := not_nonempty_iff_eq_empty.mp h
      simp [ee,cost,pr_true]

end
end PL567.RandomBlock
end

section
open Finset
open scoped Classical
namespace PL567

theorem pr_restrict {ι : Type} [DecidableEq ι] {s : Finset ι} {p : ι → ℝ}
    (_hp : Valid p) (P : Prop) (E : Finset ι → Prop) {b : ℝ}
    (hb : 0 ≤ b) (he : P → pr s p E ≤ b) :
    pr s p (fun t => P ∧ E t) ≤ b := by
  by_cases h : P
  · simpa [h] using he h
  · simpa [h,pr,avg] using hb

namespace RandomBlock
noncomputable section
variable {S V : Type} [Fintype S] [Fintype V] {k r : ℕ} {w μ : ℝ}

theorem slots_sum (a : Half r → Half r) :
    ∑ i, (slot a i).card = Fintype.card (Half r) := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
    (f:=a) fun i _ => mem_univ _).symm

def pathCost (k r n : ℕ) (ρ : ℝ) :=
  (n:ℝ)^k * ((n:ℝ)^r * ((Fintype.card (Half r → Half r):ℝ) *
    ((k+1:ℝ)^(Fintype.card (Half r)) * ρ^(Fintype.card (Half r)))))

theorem tie_bound (R : Rates S V w μ) (k r : ℕ) (F : Finset (Finset (S ↪ V))) :
    cond (trials S V) (bern S V w) F (fun t => Crowd (Tie t) k r) ≤
      pathCost k r (Fintype.card V) (rho (Fintype.card S) (Fintype.card V) μ) := by
  have inc : Monotone (fun t : Finset (S ↪ V) => Crowd (Tie t) k r) := by
    rintro t t' h ⟨f,g,ig,ne,wit⟩
    refine ⟨f,g,ig,ne,?_⟩
    intro j
    obtain ⟨u,v,e,he,d,hd,z⟩ := wit j
    exact ⟨u,v,e,h he,d,h hd,z⟩
  have hp : Valid (fun _ : S ↪ V => w) := R.valid
  have hρ := rho_nonneg R.seed R.size (le_trans zero_le_one R.mean)
  let p₁ := rho (Fintype.card S) (Fintype.card V) μ
  let D := (k+1:ℝ)^(Fintype.card (Half r)) * p₁^(Fintype.card (Half r))
  have hd : 0 ≤ D := mul_nonneg (by positivity) (pow_nonneg hρ _)
  let Flag := fun (f : Fin k → V) (g : Fin r → V) (a : Half r → Half r)
    (t : Finset (S ↪ V)) =>
    (Function.Injective g ∧ (∀ i j, f i ≠ g j) ∧ Separate a) ∧ Joint (hit S f g a) t
  have eligible (f : Fin k → V) (g : Fin r → V) (a : Half r → Half r) :
      pr univ (fun _ => w) (Flag f g a) ≤ D := by
    refine pr_restrict hp _ _ hd ?_
    rintro ⟨ig,ne,sep⟩
    refine (joint hp (hit S f g a)).trans ?_
    have h := prod_le_prod₀ (s:=univ)
      (fun i _ => sum_nonneg (fun _ _ => cost_nn hp univ _))
      (fun i _ => hit_bound R.seed R.size R.nn R.mean (fun x => (R.point x).le) ig ne sep i)
    rw [prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum,slots_sum] at h
    exact h
  let E := fun t => ∃ f g a, Flag f g a t
  have sub : ∀ t : Finset (S ↪ V), t ⊆ univ → Crowd (Tie t) k r → E t := by
    rintro t _ ⟨f,g,ig,ne,h⟩
    obtain ⟨a,e,z⟩ := tie_witness h
    exact ⟨f,g,a,⟨ig,ne,e⟩,z⟩
  refine (cond_increasing R.valid (trials S V) F inc).trans ((pr_mono hp sub).trans ?_)
  have h₁ (f : Fin k → V) (g : Fin r → V) :=
    union_const hp univ (Flag f g) (eligible f g)
  let A := fun f g t => ∃ a, Flag f g a t
  have h₂ (f : Fin k → V) := union_const hp univ (A f) (h₁ f)
  have h₃ := union_const hp univ (fun f t => ∃ g, A f g t) h₂
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h₃
  unfold pathCost
  simp only [Fintype.card_fun,Nat.cast_pow]
  exact h₃

end
end RandomBlock
end PL567
end
