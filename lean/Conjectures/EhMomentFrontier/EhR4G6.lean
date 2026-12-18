import Conjectures.EhMomentFrontier.EhR4G1
import Conjectures.EhMomentFrontier.EhR4G4
import Conjectures.EhMomentFrontier.EhR4G5
import Conjectures.EhMomentFrontier.EhTotientLowerPrimeFactors

open Finset
open scoped Classical ComplexConjugate

namespace FourthTransfer
noncomputable section
variable {G : Type} [CommGroup G] [Fintype G]

def corr (f g : G → ℂ) (a : G) := ∑ t, f (a*t) * conj (g t)
def full (f : G → ℂ) : ℝ := ∑ a, Complex.normSq (corr f f a)
def gram (f : G → ℂ) : ℝ := ∑ a ∈ univ.erase 1, Complex.normSq (corr f f a)

lemma sq_corr (f g : G → ℂ) (a : G) :
    (Complex.normSq (corr f g a) : ℂ) =
    ∑ t, ∑ u, (f (a*t)*conj (f (a*u))) * conj (g t * conj (g u)) := by
  rw [← Complex.mul_conj]
  unfold corr
  rw [map_sum,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  simp only [map_mul,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by ring

lemma corr_pair (f g : G → ℂ) :
    (∑ a, (Complex.normSq (corr f g a) : ℂ)) =
      ∑ k, corr f f k * conj (corr g g k) := by
  simp_rw [sq_corr]
  have he (a : G) :
      (∑ t, ∑ u, (f (a*t)*conj (f (a*u))) * conj (g t * conj (g u))) =
      ∑ k, ∑ u, (f (k*(a*u))*conj (f (a*u))) * conj (g (k*u) * conj (g u)) := by
    rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun k u =>
      (f (k*(a*u))*conj (f (a*u))) * conj (g (k*u) * conj (g u)))]
    refine sum_congr rfl fun u _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight u) (fun t =>
      (f (a*t)*conj (f (a*u))) * conj (g t * conj (g u)))]
    exact sum_congr rfl fun k _ => by simp [mul_left_comm a k]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  unfold corr
  rw [map_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_mul]
  exact congrArg (fun c => c * conj (g (k*u)*conj (g u))) (Equiv.sum_comp (Equiv.mulRight u)
    (fun t => f (k*t)*conj (f t)))


lemma sum_re_ratio (f g : G → ℂ) :
    (∑ a, Complex.normSq (corr f g a)) ≤ full f / 120 + 30 * full g := by
  have hh := congrArg Complex.re (corr_pair f g)
  rw [Complex.re_sum,Complex.re_sum] at hh
  simp only [Complex.ofReal_re] at hh
  rw [hh,full,full,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  nlinarith only [sq_nonneg (‖corr f f k‖ - 60 * ‖corr g g k‖)]

lemma sum4 (a b c d : ℂ) :
    Complex.normSq (a + b + c + d) ≤ 5/4 * Complex.normSq a +
      15 * (Complex.normSq b + Complex.normSq c + Complex.normSq d) := by
  have h : ‖a+b+c+d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
    (norm_add_le _ _).trans (add_le_add_left
      ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
  simp only [Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖a‖ - 4*(‖b‖+‖c‖+‖d‖)),sq_nonneg (‖b‖-‖c‖),
    sq_nonneg (‖d‖-‖c‖),sq_nonneg (‖b‖-‖d‖)]

lemma full_nn (f : G → ℂ) : 0 ≤ full f :=
  sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma full_add (f g : G → ℂ) :
    full (f+g) ≤ 3/2 * full f + 915 * full g := by
  have he (a : G) : corr (f+g) (f+g) a =
      corr f f a + corr f g a + corr g f a + corr g g a := by
    simp only [corr,Pi.add_apply,map_add,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hk : (∑ a, Complex.normSq (corr g f a)) = ∑ a, Complex.normSq (corr f g a) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_sum,corr_pair,corr_pair]
    have hm := congrArg (starRingEnd ℂ) (corr_pair f g)
    simp only [map_sum,Complex.conj_ofReal,map_mul,starRingEnd_self_apply] at hm
    rw [← corr_pair f g,hm]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  unfold full
  simp_rw [he]
  refine (sum_le_sum fun a _ =>
    sum4 (corr f f a) (corr f g a) (corr g f a) (corr g g a)).trans ?_
  simp only [sum_add_distrib,← mul_sum,hk]
  have h := sum_re_ratio f g
  unfold full at h
  linarith only [h]

lemma corr_major (g : G → ℂ) (A : Finset G) (B : ℝ) (hb : 0 ≤ B)
    (hs : ∀ t ∉ A, g t = 0) (hg : ∀ t, ‖g t‖ ≤ B) (a : G) :
    ‖corr g g a‖ ≤ ((A.filter fun t => a*t ∈ A).card : ℝ)*B^2 := by
  let U := A.filter fun t => a*t ∈ A
  have h : corr g g a = ∑ t ∈ U, g (a*t)*conj (g t) := by
    symm
    refine sum_subset (subset_univ U) fun t _ ht => ?_
    by_cases h1 : t ∈ A
    · have h2 : a*t ∉ A := fun ha => ht (mem_filter.mpr ⟨h1,ha⟩)
      rw [hs _ h2,zero_mul]
    · rw [hs _ h1,map_zero,mul_zero]
  rw [h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ U, B^2 := by
      refine sum_le_sum fun t _ => ?_
      rw [norm_mul,RCLike.norm_conj,sq]
      exact mul_le_mul (hg _) (hg _) (norm_nonneg _) hb
    _ = _ := by rw [sum_const,nsmul_eq_mul]

lemma sparse (g : G → ℂ) (A : Finset G) (B : ℝ) (hb : 0 ≤ B)
    (hs : ∀ t ∉ A, g t = 0) (hg : ∀ t, ‖g t‖ ≤ B) :
    full g ≤ (A.card:ℝ)^3 * B^4 := by
  let N (a : G) := ((A.filter fun t => a*t ∈ A).card : ℝ)
  have he : ∑ a, N a = (A.card:ℝ)^2 := by
    have he' (a : G) : N a = ∑ t ∈ A, if a*t ∈ A then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [he']
    rw [sum_comm]
    have h (t : G) : (∑ a : G, if a*t ∈ A then (1:ℝ) else 0) = A.card := by
      refine (Equiv.sum_comp (Equiv.mulRight t) (fun x => if x ∈ A then (1:ℝ) else 0)).trans ?_
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    simp_rw [h]
    rw [sum_const,nsmul_eq_mul,sq]
  calc
    full g ≤ ∑ a, N a * ((A.card:ℝ)*B^4) := by
      refine sum_le_sum fun a _ => ?_
      rw [Complex.normSq_eq_norm_sq]
      refine (pow_le_pow_left₀ (norm_nonneg _) (corr_major g A B hb hs hg a) 2).trans ?_
      change (N a * B^2)^2 ≤ _
      rw [mul_pow,← pow_mul,sq (N a),mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity))
        (by unfold N; positivity)
    _ = _ := by rw [← sum_mul,he]; ring

lemma cutoff_compare (f g : G → ℂ) (A : Finset G) (B : ℝ) (hb : 0 ≤ B)
    (hs : ∀ t ∉ A, g t = 0) (hf : ∀ t, ‖f t‖ ≤ B) (hg : ∀ t, ‖g t‖ ≤ B) :
    gram (f+g) ≤ 3/2 * gram f +
      (2*(Fintype.card G:ℝ)^2 + 915*(A.card:ℝ)^3)*B^4 := by
  have he (v : G → ℂ) : full v = Complex.normSq (corr v v 1) + gram v :=
    (add_sum_erase _ _ (mem_univ _)).symm
  have hh : Complex.normSq (corr f f 1) ≤ (Fintype.card G:ℝ)^2 * B^4 := by
    have hu := corr_major f univ B hb (by simp) hf 1
    simp only [mem_univ,filter_true,card_univ] at hu
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by rw [mul_pow,← pow_mul])
  have h := full_add f g
  rw [he (f+g),he f] at h
  linarith only [h,hh,Complex.normSq_nonneg (corr (f+g) (f+g) 1),
    Complex.normSq_nonneg (corr f f 1),sparse g A B hb hs hg]

end
end FourthTransfer

namespace DivisorCost
noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

lemma tau_nn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

lemma tau_mul (a b : ℕ) (h : a*b ≠ 0) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn (fun t => t.1*t.2)
  intro n hn
  obtain ⟨u,v,hu,hv,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hn)
  exact ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,left_ne_zero_of_mul h⟩,
    Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul h⟩⟩,he.symm⟩

def mass (k n : ℕ) : ℝ := tau n ^ k / n

lemma mass_nn (k n : ℕ) : 0 ≤ mass k n :=
  div_nonneg (pow_nonneg (tau_nn _) _) (Nat.cast_nonneg _)

lemma step (k n : ℕ) : mass (k+1) n ≤ ∑ t ∈ n.divisorsAntidiagonal, mass k t.1 * mass k t.2 := by
  have hcard : tau n ≤ (n.divisorsAntidiagonal.card:ℝ) := by
    unfold tau
    rw [← Nat.image_fst_divisorsAntidiagonal]
    exact Nat.cast_le.mpr card_image_le
  calc
    _ = tau n * mass k n := by unfold mass; rw [pow_succ',mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mass_nn _ _)
    _ = ∑ _t ∈ n.divisorsAntidiagonal, mass k n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp ht
      subst n
      unfold mass
      rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) (tau_mul _ _ hn) _) (by positivity)

lemma mass_step (k D : ℕ) :
    (∑ n ∈ Icc 1 D, mass (k+1) n) ≤ (∑ n ∈ Icc 1 D, mass k n)^2 := by
  have hd : Set.PairwiseDisjoint (↑(Icc 1 D)) Nat.divisorsAntidiagonal := by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro t hi hj
    exact hij ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hj).1)
  have hsub : (Icc 1 D).biUnion Nat.divisorsAntidiagonal ⊆ Icc 1 D ×ˢ Icc 1 D := by
    intro t ht
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
    obtain ⟨hi,hD⟩ := mem_Icc.mp hi
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (by omega) hD,
      show Ioc 0 D = Icc 1 D by ext j; simp; omega] at ht
    exact (mem_filter.mp ht).1
  refine (sum_le_sum fun n _ => step k n).trans ?_
  rw [← sum_biUnion hd,sq,sum_mul_sum,← sum_product']
  exact sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => mul_nonneg (mass_nn k t.1) (mass_nn k t.2)

lemma harmonic (D : ℕ) (hD : 0 < D) :
    (∑ n ∈ Icc 1 D, (1:ℝ)/n) ≤ 1 + Real.log D := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h1 : (0:ℝ) < n := by exact_mod_cast hn
    have h2 : (0:ℝ) < n+1 := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne',inv_div] at hl
    have he : 1 - (n:ℝ)/(n+1) = 1/((n:ℝ)+1) := by
      rw [sub_eq_iff_eq_add,← add_div,add_comm,div_self h2.ne']
    rw [he] at hl
    simp only [Nat.cast_succ]
    linarith

lemma upper (k D : ℕ) (hD : 0 < D) :
    (∑ n ∈ Icc 1 D, mass k n) ≤ (1 + Real.log D)^(2^k : ℕ) := by
  induction k with
  | zero => simpa [mass] using harmonic D hD
  | succ k ih =>
    rw [pow_succ 2 k,pow_mul]
    exact (mass_step _ _).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => mass_nn _ _) ih 2)

lemma cube_bound (D : ℕ) (hD : 0 < D) :
    (∑ n ∈ Icc 1 D, (n.divisors.card:ℝ)^3) ≤ D * (1 + Real.log D)^8 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (upper 3 D hD) (by positivity : (0:ℝ) ≤ D))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,h⟩ := mem_Icc.mp hn
  have he : (0:ℝ) < n := by exact_mod_cast hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (mass_nn _ _))
  rw [mass,mul_div_cancel₀ _ he.ne']
  exact le_rfl

end
end DivisorCost

namespace ConductorCut
noncomputable section

abbrev Char := EhG5.Char
abbrev b (x : ℝ) (q : ℕ) (χ : Char q) := EhG5Coeff.b x χ
abbrev high (x : ℝ) (D q : ℕ) := EhG5Coeff.v x (D^2) q
abbrev H := EhG5.gram

def small (q D : ℕ) := univ.filter fun χ : Char q => χ.conductor ^ 3 ≤ D^2

lemma char_card (q : ℕ) [NeZero q] : Fintype.card (Char q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

lemma fiber_le (q : ℕ) [NeZero q] (S : Finset (Char q)) (d : ℕ) (hd : d ∈ q.divisors) :
    (S.filter fun χ => χ.conductor = d).card ≤ d := by
  have h := Nat.dvd_of_mem_divisors hd
  let _ : NeZero d := ⟨(Nat.pos_of_mem_divisors hd).ne'⟩
  refine le_trans (b := (univ : Finset (Char d)).card) ?_ ?_
  · apply card_le_card_of_surjOn (DirichletCharacter.changeLevel h)
    intro χ hχ
    obtain ⟨_,ψ,hψ⟩ := (χ.mem_conductorSet_iff_conductor_dvd h).mpr
      (dvd_of_eq (mem_filter.mp hχ).2)
    exact ⟨ψ,mem_univ _,hψ.symm⟩
  · rw [card_univ,char_card]
    exact Nat.totient_le _

lemma small_card (q D : ℕ) [NeZero q] :
    ((small q D).card:ℝ)^3 ≤ (q.divisors.card:ℝ)^3 * (D:ℝ)^2 := by
  by_cases hn : (small q D).Nonempty
  · let f : Char q → ℕ := fun χ => χ.conductor
    obtain ⟨χ,hχ,hm⟩ := exists_max_image _ f hn
    have hh : (small q D).card ≤ q.divisors.card * f χ := by
      have hr : Set.MapsTo f ↑(small q D) ↑q.divisors :=
        fun ψ _ => Nat.mem_divisors.mpr ⟨ψ.conductor_dvd_level,NeZero.ne q⟩
      rw [card_eq_sum_card_fiberwise hr]
      calc
        _ ≤ ∑ _d ∈ q.divisors, f χ := by
          refine sum_le_sum fun d hd => ?_
          by_cases he : d ≤ f χ
          · exact (fiber_le q _ _ hd).trans he
          · have hem : ((small q D).filter fun ψ => f ψ = d) = ∅ := by
              apply eq_empty_of_forall_notMem
              intro ψ hψ
              obtain ⟨hψ,hfd⟩ := mem_filter.mp hψ
              exact he (hfd ▸ hm ψ hψ)
            rw [hem,card_empty]
            exact Nat.zero_le _
        _ = _ := by rw [sum_const,smul_eq_mul]
    have hh' := Nat.pow_le_pow_left hh 3
    rw [mul_pow] at hh'
    exact_mod_cast hh'.trans (Nat.mul_le_mul_left _ (show (f χ)^3 ≤ D^2 from
      (mem_filter.mp hχ).2))
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0)]
    positivity

lemma gram_eq (q : ℕ) [NeZero q] (v : Char q → ℂ) : H q v = FourthTransfer.gram v := by
  unfold H EhG5.gram FourthTransfer.gram
  congr 1

lemma high_le (x : ℝ) (D q : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ χ, ‖b x q χ‖ ≤ M) (χ : Char q) : ‖high x D q χ‖ ≤ M := by
  unfold high EhG5Coeff.v
  split
  · exact h χ
  · simpa using hm

def F (x : ℝ) (t : ℕ) := ∑ q ∈ Icc 1 t, H q (b x q)
def T (x : ℝ) (D t : ℕ) := ∑ q ∈ Icc 1 t, H q (high x D q)

lemma H_nn (q : ℕ) (v : Char q → ℂ) : 0 ≤ H q v :=
  sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma T_nn (x : ℝ) (D t : ℕ) : 0 ≤ T x D t := sum_nonneg fun _ _ => H_nn _ _

lemma F_nn (x : ℝ) (t : ℕ) : 0 ≤ F x t := sum_nonneg fun _ _ => H_nn _ _

def err (q D : ℕ) (M : ℝ) := 1000 * (q.divisors.card:ℝ)^3 * (D:ℝ)^2 * M^4

lemma single_compare (q D : ℕ) (hq : q ∈ Icc 1 D) (M : ℝ) (hm : 0 ≤ M)
    (v w : Char q → ℂ) (hw : ∀ χ, ‖w χ‖ ≤ M)
    (hs : ∀ χ ∉ small q D, v χ = w χ) (hd : ∀ χ, ‖v χ - w χ‖ ≤ M) :
    H q v ≤ 3/2 * H q w + err q D M := by
  obtain ⟨hq,hD⟩ := mem_Icc.mp hq
  let _ : NeZero q := ⟨by omega⟩
  have he := FourthTransfer.cutoff_compare w (v-w) (small q D) M hm
    (fun t ht => sub_eq_zero.mpr (hs t ht)) hw hd
  rw [add_sub_cancel,← gram_eq,← gram_eq,char_card] at he
  have ht : (q.totient:ℝ)^2 ≤ (q.divisors.card:ℝ)^3 * (D:ℝ)^2 := by
    have h1 : 1 ≤ q.divisors.card :=
      card_pos.mpr ⟨q,Nat.mem_divisors_self q (by omega)⟩
    exact_mod_cast (show q.totient^2 ≤ q.divisors.card^3 * D^2 from
      (Nat.pow_le_pow_left ((Nat.totient_le _).trans hD) _).trans
        (Nat.le_mul_of_pos_left _ (by positivity)))
  unfold err
  linarith only [he,mul_le_mul_of_nonneg_right ht (show 0 ≤ M^4 by positivity),
    mul_le_mul_of_nonneg_right (small_card q D) (show 0 ≤ M^4 by positivity),
    show 0 ≤ (q.divisors.card:ℝ)^3*(D:ℝ)^2*M^4 by positivity]

lemma err_sum {D t : ℕ} (ht : t ≤ D) (hD : 0 < D) (M : ℝ)
    (hm : 1 + Real.log D ≤ M) :
    ∑ q ∈ Icc 1 t, err q D M ≤ 1000 * M^12 * (D:ℝ)^2 * t := by
  by_cases hz : t = 0
  · simp [hz]
  have ht' : 0 < t := Nat.pos_of_ne_zero hz
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht')
  have h2 := Real.log_le_log (show (0:ℝ) < t by exact_mod_cast ht') (Nat.cast_le.mpr ht)
  have h := (DivisorCost.cube_bound t ht').trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (show 1 + Real.log t ≤ M by
      linarith) 8) (Nat.cast_nonneg t))
  simp only [err,← sum_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (D:ℝ)^2 * M^4)]

lemma compare (x M : ℝ) (D t : ℕ) (hD : 0 < D) (ht : t ≤ D)
    (hm : 1 + Real.log D ≤ M) (hb : ∀ q ∈ Icc 1 D, ∀ χ, ‖b x q χ‖ ≤ M) :
    F x t ≤ 3/2 * T x D t + 1000 * M^12 * D^2 * t ∧
    T x D t ≤ 3/2 * F x t + 1000 * M^12 * D^2 * t := by
  have hm0 : 0 ≤ M := by linarith [Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)]
  have he (q) (hq : q ∈ Icc 1 t) : q ∈ Icc 1 D := Icc_subset_Icc_right ht hq
  have hs (q) (χ) (hc : χ ∉ small q D) : b x q χ = high x D q χ := by
    simp only [small,mem_filter,mem_univ,true_and,not_le] at hc
    exact (ite_eq_left hc).symm
  have hd (q) (hq : q ∈ Icc 1 t) (χ) : ‖b x q χ - high x D q χ‖ ≤ M := by
    unfold high EhG5Coeff.v
    split
    · simpa [b] using hm0
    · simpa only [sub_zero] using hb q (he q hq) χ
  unfold F T
  constructor
  · refine le_trans ?_ (add_le_add le_rfl (err_sum ht hD M hm))
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun q hq => single_compare _ _ (he q hq) _ hm0 _ _
      (high_le _ _ _ hm0 (hb _ (he q hq))) (hs q) (hd q hq)
  · refine le_trans ?_ (add_le_add le_rfl (err_sum ht hD M hm))
    rw [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun q hq => single_compare _ _ (he q hq) _ hm0 _ _ (hb _ (he q hq))
      (fun χ hc => (hs q χ hc).symm) (fun χ => by rw [norm_sub_rev]; exact hd q hq χ)

end
end ConductorCut

namespace ExcludedRows
noncomputable section
variable {G : Type} [CommGroup G] [Fintype G]

def distinct (a b c d : G) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  a*c ≠ 1 ∧ a*d ≠ 1 ∧ b*c ≠ 1 ∧ b*d ≠ 1

def hit (u v : G) : ℝ := if u = v then 1 else 0

def exceptions (a b c : G) :=
  hit b a + hit c a + hit c b + hit b (a⁻¹*(c*c)) +
    hit c a⁻¹ + hit c (a*b*a) + hit c b⁻¹ + hit c (a*b*b)

omit [CommGroup G] [Fintype G] in
lemma hit_nn (u v : G) : 0 ≤ hit u v := by unfold hit; split <;> norm_num

omit [Fintype G] in
lemma ex_nn (a b c : G) : 0 ≤ exceptions a b c := by
  unfold exceptions
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (hit_nn _ _) (hit_nn _ _)) (hit_nn _ _)) (hit_nn _ _))
    (hit_nn _ _)) (hit_nn _ _)) (hit_nn _ _)) (hit_nn _ _)

set_option maxHeartbeats 600000 in
omit [Fintype G] in
lemma ex_one (a b c d : G) (h : a*b = c*d) (hd : ¬distinct a b c d) :
    1 ≤ exceptions a b c := by
  by_contra! hlt
  unfold exceptions at hlt
  have hh := hit_nn b a
  have hi := hit_nn c a
  have hj := hit_nn c b
  have hk := hit_nn b (a⁻¹*(c*c))
  have hl := hit_nn c a⁻¹
  have hm := hit_nn c (a*b*a)
  have hn := hit_nn c b⁻¹
  have ho := hit_nn c (a*b*b)
  have hh1 {u v : G} (e : u = v) : hit u v = 1 := ite_eq_left e
  have hba : b ≠ a := fun e => by rw [hh1 e] at hlt; linarith
  have hca : c ≠ a := fun e => by rw [hh1 e] at hlt; linarith
  have hcb : c ≠ b := fun e => by rw [hh1 e] at hlt; linarith
  apply hd
  refine ⟨hba.symm,hca.symm,?_,hcb.symm,?_,?_,?_,?_,?_,?_⟩
  · intro he
    rw [he,mul_comm d b] at h
    exact hcb (mul_right_cancel h.symm)
  · intro he
    rw [he] at h
    exact hca (mul_right_cancel h.symm)
  · intro he
    rw [← he] at h
    have e : b = a⁻¹*(c*c) := by rw [← h,inv_mul_cancel_left]
    rw [hh1 e] at hlt
    linarith
  · intro he
    have e : c = a⁻¹ := (inv_eq_of_mul_eq_one_right he).symm
    rw [hh1 e] at hlt
    linarith
  · intro he
    have e : c = a*b*a := by rw [h,mul_assoc,mul_comm d a,he,mul_one]
    rw [hh1 e] at hlt
    linarith
  · intro he
    have e : c = b⁻¹ := (inv_eq_of_mul_eq_one_right he).symm
    rw [hh1 e] at hlt
    linarith
  · intro he
    have e : c = a*b*b := by rw [h,mul_assoc,mul_comm d b,he,mul_one]
    rw [hh1 e] at hlt
    linarith

omit [CommGroup G] in
lemma hit_sum (u : G) : ∑ v, hit v u = 1 := by simp [hit]

lemma exceptions_sum (a : G) : ∑ b, ∑ c, exceptions a b c = 8 * Fintype.card G := by
  have h1 : (∑ b : G, ∑ _c : G, hit b a) = Fintype.card G := by
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,hit_sum,mul_one]
  have h2 : (∑ b, ∑ c, hit b (a⁻¹*(c*c))) = Fintype.card G := by
    rw [sum_comm]
    simp [hit_sum]
  simp only [exceptions,sum_add_distrib,h1,h2,hit_sum]
  simp
  ring

lemma budget (P : Prop) (f : G → G → G → G → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hf : ∀ a b c d, f a b c d ≠ 0 → a*b = c*d ∧ (P → ¬ distinct a b c d) ∧
      |f a b c d| ≤ B) :
    |∑ a, ∑ b, ∑ c, ∑ d, f a b c d| ≤
      (if P then 8 * (Fintype.card G:ℝ)^2 else (Fintype.card G:ℝ)^3) * B := by
  let U (a b c : G) := if P then exceptions a b c else 1
  have h (a b c : G) : |∑ d, f a b c d| ≤ U a b c * B := by
    have hu : 0 ≤ U a b c := by
      unfold U
      split
      · exact ex_nn _ _ _
      · exact zero_le_one
    rw [sum_eq_single_of_mem (c⁻¹*(a*b)) (mem_univ _)]
    · by_cases hz : f a b c (c⁻¹*(a*b)) = 0
      · rw [hz,abs_zero]
        exact mul_nonneg hu hb
      · obtain ⟨he,hd,hb'⟩ := hf _ _ _ _ hz
        refine hb'.trans (le_mul_of_one_le_left hb ?_)
        unfold U
        split
        · rename_i hp
          exact ex_one _ _ _ _ he (hd hp)
        · exact le_rfl
    · intro d _ hd
      by_contra hne
      rw [(hf _ _ _ _ hne).1,inv_mul_cancel_left] at hd
      exact hd rfl
  calc
    _ ≤ ∑ a, ∑ b, ∑ c, U a b c * B := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => h a b c)
    _ = _ := by
      simp only [← sum_mul]
      apply congrArg (fun z : ℝ => z * B)
      by_cases hp : P
      · simp [U,hp,exceptions_sum]
        ring
      · simp [U,hp]
        ring

lemma small_moduli (D : ℕ) :
    (∑ q ∈ Icc 1 D, if D^3 < q^4 then (0:ℝ) else (q:ℝ)^3) ≤ (D:ℝ)^3 := by
  let J := (Icc 1 D).filter fun q => ¬D^3 < q^4
  have he : (∑ q ∈ Icc 1 D, if D^3 < q^4 then (0:ℝ) else (q:ℝ)^3) =
      ∑ q ∈ J, (q:ℝ)^3 := by
    unfold J
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases hi : D^3 < i^4 <;> simp only [hi,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
  rw [he]
  by_cases h : J.Nonempty
  · obtain ⟨k,hk,hm⟩ := exists_max_image J id h
    have hsub : J ⊆ Icc 1 k := fun i hi =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hm i hi⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    calc
      _ ≤ ∑ _q ∈ J, (k:ℝ)^3 :=
        sum_le_sum fun q hq => by exact_mod_cast Nat.pow_le_pow_left (show q ≤ k from hm q hq) 3
      _ = (J.card:ℝ) * k^3 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ (k:ℝ)*k^3 := mul_le_mul_of_nonneg_right (by exact_mod_cast (show J.card ≤ k by omega))
        (by positivity)
      _ ≤ _ := by
        rw [← pow_succ']
        exact_mod_cast le_of_not_gt (mem_filter.mp hk).2
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    positivity

end
end ExcludedRows

namespace ConductorCut
noncomputable section

def keep (x : ℝ) (D q : ℕ) (α β γ δ : Char q) :=
  if D ^ 3 < q ^ 4 ∧ α * β = γ * δ ∧ α * β ≠ 1 ∧
    α ≠ β ∧ α ≠ γ ∧ α ≠ δ ∧ β ≠ γ ∧ β ≠ δ ∧ γ ≠ δ ∧
    α * γ ≠ 1 ∧ α * δ ≠ 1 ∧
    β * γ ≠ 1 ∧ β * δ ≠ 1 ∧
    Nat.lcm (Nat.lcm α.conductor β.conductor)
      (Nat.lcm γ.conductor δ.conductor) = q ∧
    D ^ 2 < α.conductor ^ 3 ∧ D ^ 2 < β.conductor ^ 3 ∧
    D ^ 2 < γ.conductor ^ 3 ∧ D ^ 2 < δ.conductor ^ 3 then
    (b x q α * b x q β * star (b x q γ * b x q δ)).re else 0

def restricted (x : ℝ) (D q : ℕ) :=
  ∑ α, ∑ β, ∑ γ, ∑ δ, keep x D q α β γ δ
def S (x : ℝ) (D : ℕ) := ∑ q ∈ Icc 1 D, restricted x D q
def row (x : ℝ) (D q : ℕ) := EhG5.row (high x D) q
def A (x : ℝ) (D : ℕ) := ∑ q ∈ Icc 1 D, row x D q

def raw (x : ℝ) (D q : ℕ) (a b c d : Char q) : ℝ :=
  if a*b = c*d ∧ a*b ≠ 1 ∧
    Nat.lcm (Nat.lcm a.conductor b.conductor) (Nat.lcm c.conductor d.conductor) = q then
    (high x D q a * high x D q b * star (high x D q c * high x D q d)).re else 0

lemma keep_eq (x : ℝ) (D q : ℕ) (a b c d : Char q) :
    keep x D q a b c d = if D^3 < q^4 ∧ ExcludedRows.distinct a b c d
      then raw x D q a b c d else 0 := by
  have he : (D^3 < q^4 ∧ a*b = c*d ∧ a*b ≠ 1 ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      a*c ≠ 1 ∧ a*d ≠ 1 ∧ b*c ≠ 1 ∧ b*d ≠ 1 ∧
      Nat.lcm (Nat.lcm a.conductor b.conductor) (Nat.lcm c.conductor d.conductor) = q ∧
      D^2 < a.conductor^3 ∧ D^2 < b.conductor^3 ∧ D^2 < c.conductor^3 ∧ D^2 < d.conductor^3) ↔
      (D^3 < q^4 ∧ ExcludedRows.distinct a b c d) ∧
      (a*b = c*d ∧ a*b ≠ 1 ∧
      Nat.lcm (Nat.lcm a.conductor b.conductor) (Nat.lcm c.conductor d.conductor) = q) ∧
      (D^2 < a.conductor^3 ∧ D^2 < b.conductor^3 ∧ D^2 < c.conductor^3 ∧ D^2 < d.conductor^3) := by
    unfold ExcludedRows.distinct
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h⟩
      exact ⟨⟨h₁,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩,⟨h₂,h₃,h₁₄⟩,h⟩
    · rintro ⟨⟨h₁,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩,⟨h₂,h₃,h₁₄⟩,h⟩
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h⟩
  unfold keep raw
  simp only [he]
  by_cases h₁ : D^3 < q^4 ∧ ExcludedRows.distinct a b c d
  · by_cases h₂ : a*b = c*d ∧ a*b ≠ 1 ∧
        Nat.lcm (Nat.lcm a.conductor b.conductor) (Nat.lcm c.conductor d.conductor) = q
    · rw [ite_eq_left h₁,ite_eq_left h₂]
      simp only [and_iff_right h₁,and_iff_right h₂]
      unfold high EhG5Coeff.v
      by_cases ha : D^2 < a.conductor^3
      · by_cases hb : D^2 < b.conductor^3
        · by_cases hc : D^2 < c.conductor^3
          · by_cases hd : D^2 < d.conductor^3 <;> simp [ha,hb,hc,hd,ConductorCut.b]
          · simp [ha,hb,hc]
        · simp [ha,hb]
      · simp [ha]
    · rw [ite_eq_left h₁,ite_eq_right h₂,ite_eq_right (fun h => h₂ h.2.1)]
  · rw [ite_eq_right h₁,ite_eq_right (fun h => h₁ h.1)]

lemma row_bound (x : ℝ) (D q : ℕ) [NeZero q] (M : ℝ) (hm : 0 ≤ M)
    (hb : ∀ χ, ‖b x q χ‖ ≤ M) :
    |row x D q - restricted x D q| ≤
      (8*(q:ℝ)^2 + if D^3 < q^4 then 0 else (q:ℝ)^3) * M^4 := by
  have hre : row x D q = ∑ a, ∑ b, ∑ c, ∑ d, raw x D q a b c d :=
    EhG5.row_expansion _ _
  rw [hre,restricted]
  simp only [← sum_sub_distrib]
  refine le_trans (ExcludedRows.budget (D^3 < q^4) _ (M^4) (by positivity) ?_) ?_
  · intro a b c d hne
    rw [keep_eq] at hne ⊢
    by_cases hh : D^3 < q^4 ∧ ExcludedRows.distinct a b c d
    · rw [ite_eq_left hh,sub_self] at hne
      exact (hne rfl).elim
    rw [ite_eq_right hh,sub_zero] at hne ⊢
    unfold raw at hne ⊢
    split at hne
    · rename_i he
      rw [ite_eq_left he]
      refine ⟨he.1,fun h h' => hh ⟨h,h'⟩,(Complex.abs_re_le_norm _).trans ?_⟩
      have hl := high_le x D q hm hb
      rw [norm_mul,norm_star,norm_mul,norm_mul,show M^4 = M*M*(M*M) by ring]
      exact mul_le_mul
        (mul_le_mul (hl a) (hl b) (norm_nonneg _) hm)
        (mul_le_mul (hl c) (hl d) (norm_nonneg _) hm) (by positivity) (by positivity)
    · exact (hne rfl).elim
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [char_card]
    have ht := Nat.cast_le (α:=ℝ) |>.mpr (Nat.totient_le q)
    split
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by norm_num)
    · exact (pow_le_pow_left₀ (by positivity) ht 3).trans (le_add_of_nonneg_left (by positivity))

lemma mask_error (x : ℝ) (D : ℕ) (M : ℝ) (hm : 0 ≤ M)
    (hb : ∀ q ∈ Icc 1 D, ∀ χ, ‖b x q χ‖ ≤ M) :
    |A x D - S x D| ≤ 9 * (D:ℝ)^3 * M^4 := by
  unfold A S
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (q : ℕ) (hq : q ∈ Icc 1 D) :
      |row x D q - restricted x D q| ≤
        (8*(D:ℝ)^2 + if D^3 < q^4 then 0 else (q:ℝ)^3) * M^4 := by
    let _ : NeZero q := ⟨(show 0 < q from (mem_Icc.mp hq).1).ne'⟩
    refine (row_bound _ _ _ _ hm (hb q hq)).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (Nat.cast_le.mpr (mem_Icc.mp hq).2) _) (by norm_num)) le_rfl) (by positivity)
  refine (sum_le_sum he).trans ?_
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_right (by linarith only [ExcludedRows.small_moduli D])
    (by positivity)

end
end ConductorCut

namespace ConductorCut
noncomputable section

lemma tail_three (D : ℕ) : ∑ k ∈ Icc 2 D, 1/(k:ℝ)^3 ≤ 1/4 := by
  by_cases h : 2 ≤ D
  · suffices (∑ k ∈ Icc 2 D, 1/(k:ℝ)^3) + 1/(2*(D:ℝ)^2) ≤ 1/4 by
      exact (le_add_of_nonneg_right (by positivity)).trans this
    induction D,h using Nat.le_induction with
    | base => norm_num
    | succ D hD ih =>
      rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
      have h0 : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
      have he : 1/((D:ℝ)+1)^3 + 1/(2*((D:ℝ)+1)^2) ≤ 1/(2*(D:ℝ)^2) := by
        field_simp
        nlinarith
      linarith only [he,ih]
  · rw [Icc_eq_empty_of_lt (by omega : D < 2),sum_empty]
    norm_num

lemma split_sum (f : ℕ → ℝ) (D : ℕ) (hD : 0 < D) :
    ∑ i ∈ Icc 1 D, f i = f 1 + ∑ i ∈ Icc 2 D, f i := by
  rw [← add_sum_erase _ _ (left_mem_Icc.mpr hD),Icc_erase_left]
  have he : Ioc 1 D = Icc 2 D := by ext i; simp only [mem_Ioc,mem_Icc]; omega
  rw [he]

lemma invert (x : ℝ) (D : ℕ) (hD : 0 < D) :
    |A x D - T x D D| ≤ ∑ k ∈ Icc 2 D, T x D (D/k) := by
  have he : A x D = ∑ k ∈ Icc 1 D, (ArithmeticFunction.moebius k : ℝ) * T x D (D/k) :=
    (EhG5Inversion.summatory_identities _ _ (EhG5.gram_divisors x (D^2)) D).2
  rw [he,split_sum _ D hD,ArithmeticFunction.moebius_apply_one,Int.cast_one,one_mul,
    Nat.div_one,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul,abs_of_nonneg (T_nn _ _ _)]
  exact mul_le_of_le_one_left (T_nn _ _ _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)

lemma tail_cost (x M B : ℝ) (D : ℕ) (hD : 0 < D)
    (hm : 1 + Real.log D ≤ M) (hB : 0 ≤ B)
    (hb : ∀ q ∈ Icc 1 D, ∀ χ, ‖b x q χ‖ ≤ M)
    (hf : ∀ t : ℕ, 0 < t → t < D → F x t ≤ B * (t:ℝ)^3) :
    |A x D - T x D D| ≤ (3/8*B + 1000*M^13) * (D:ℝ)^3 := by
  have hm0 : 0 ≤ M := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)]
  have h1 : (∑ k ∈ Icc 2 D, 1/(k:ℝ)) ≤ M := by
    refine le_trans ?_ ((DivisorCost.harmonic D hD).trans hm)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide : 1 ≤ 2))
      fun _ _ _ => by positivity
  refine (invert x D hD).trans ?_
  calc
    _ ≤ ∑ k ∈ Icc 2 D, (3/2*B*D^3 * (1/(k:ℝ)^3) + 1000*M^12*D^3 * (1/(k:ℝ))) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h2,hk⟩ := mem_Icc.mp hk
      have hk0 : 0 < k := by omega
      have ht := Nat.div_lt_self hD (show 1 < k from h2)
      have hcast : (↑(D/k : ℕ):ℝ) ≤ (D:ℝ)/k := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self D k
      refine (compare x M D (D/k) hD ht.le hm hb).2.trans ?_
      have hF := (hf _ (Nat.div_pos hk hk0) ht).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcast 3) hB)
      refine (add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ) ≤ 3/2))
        (mul_le_mul_of_nonneg_left hcast
          (by positivity : 0 ≤ 1000*M^12*(D:ℝ)^2))).trans ?_
      rw [div_pow]
      simp only [div_eq_mul_inv]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      refine (add_le_add
        (mul_le_mul_of_nonneg_left (tail_three D) (by positivity : 0 ≤ 3/2*B*(D:ℝ)^3))
        (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1000*M^12*(D:ℝ)^3))).trans ?_
      exact le_of_eq (by ring)

def inputs (x M : ℝ) (D : ℕ) :=
  1 + Real.log D ≤ M ∧ ∀ q ∈ Icc 1 D, ∀ χ, ‖b x q χ‖ ≤ M

lemma inputs.low {x M : ℝ} {D : ℕ} (h : inputs x M D) (hD : 0 < D) : 1 ≤ M := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hD)
  linarith [h.1]

lemma inputs.less {x M : ℝ} {D : ℕ} (h : inputs x M D) {t : ℕ} (ht : 0 < t)
    (htD : t ≤ D) : inputs x M t := by
  refine ⟨le_trans (add_le_add le_rfl ?_) h.1,fun q hq => h.2 q (Icc_subset_Icc_right htD hq)⟩
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr htD)

lemma two_sided (x M B : ℝ) (D : ℕ) (hD : 0 < D) (h : inputs x M D) (hB : 0 ≤ B)
    (hf : ∀ t : ℕ, 0 < t → t < D → F x t ≤ B * (t:ℝ)^3) :
    S x D ≤ 3/2 * F x D + (3/8*B + 2100*M^13) * D^3 ∧
    F x D ≤ 3/2 * S x D + (9/16*B + 3000*M^13) * D^3 := by
  have hm := h.low hD
  have hm0 : 0 ≤ M := by linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (tail_cost x M B D hD h.1 hB h.2 hf)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (mask_error x D M hm0 h.2)
  obtain ⟨h₅,h₆⟩ := compare x M D D hD le_rfl h.1 h.2
  have hl := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm (by decide : 4 ≤ 13)) (by positivity : (0:ℝ) ≤ (D:ℝ)^3)
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm (by decide : 12 ≤ 13)) (by positivity : (0:ℝ) ≤ (D:ℝ)^3)
  have hn : 0 ≤ M^13 * (D:ℝ)^3 := by positivity
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hl,hu,hn]

lemma F_to_S (x M : ℝ) (D : ℕ) (hD : 0 < D) (h : inputs x M D)
    (hf : ∀ t : ℕ, 0 < t → t ≤ D → F x t ≤ M * (t:ℝ)^3) :
    S x D ≤ 10000 * M^13 * (D:ℝ)^3 := by
  have hm := h.low hD
  have hm0 : 0 ≤ M := by linarith
  have hh := (two_sided x M M D hD h hm0 fun t ht htD => hf t ht htD.le).1
  have hl := mul_le_mul_of_nonneg_right
    (show M ≤ M^13 from le_self_pow₀ hm (by decide)) (by positivity : (0:ℝ) ≤ (D:ℝ)^3)
  linarith only [hh,hf D hD le_rfl,hl,show 0 ≤ M^13 * (D:ℝ)^3 by positivity]

lemma S_to_F (x M : ℝ) (D : ℕ) (hD : 0 < D) (h : inputs x M D)
    (hs : ∀ t : ℕ, 0 < t → t ≤ D → S x t ≤ M * (t:ℝ)^3) :
    F x D ≤ 10000 * M^13 * (D:ℝ)^3 := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    have hm := h.low hD
    have hm0 : 0 ≤ M := by linarith
    have hh := (two_sided x M (10000*M^13) D hD h (by positivity) (by
      intro t ht htD
      exact ih t htD ht (h.less ht htD.le) fun r hr hrt => hs r hr (hrt.trans htD.le))).2
    have hl := mul_le_mul_of_nonneg_right
      (show M ≤ M^13 from le_self_pow₀ hm (by decide)) (by positivity : (0:ℝ) ≤ (D:ℝ)^3)
    linarith only [hh,hs D hD le_rfl,hl,show 0 ≤ M^13 * (D:ℝ)^3 by positivity]

end
end ConductorCut

namespace ConductorCut
noncomputable section

abbrev z (x : ℝ) (q : ℕ) (χ : Char q) := EhG5Coeff.z x χ

def wt (x : ℝ) (f : ℝ → ∀ q, Char q → ℂ) (q : ℕ) :=
  H q (f x q) / (q.totient:ℝ)^3

def shell (x : ℝ) (f : ℝ → ∀ q, Char q → ℂ) (D : ℕ) :=
  ∑ q ∈ Ioc (D/2) D, wt x f q

lemma mix (A B E : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : |Real.sqrt A - Real.sqrt B|^2 ≤ E) : A ≤ 2*B + 2*E ∧ B ≤ 2*A + 2*E := by
  rw [sq_abs] at h
  constructor
  · nlinarith only [h,Real.sq_sqrt ha,Real.sq_sqrt hb,
      sq_nonneg (Real.sqrt A - 2*Real.sqrt B)]
  · nlinarith only [h,Real.sq_sqrt ha,Real.sq_sqrt hb,
      sq_nonneg (Real.sqrt B - 2*Real.sqrt A)]

lemma both_coeff (u v : ℂ) (x M : ℝ) (hx : 3 ≤ x) (hm : 1 ≤ M)
    (hl : Real.log x ≤ M) (hb : ‖v‖ ≤ M)
    (he : ‖u - v‖ ≤ 2 * Real.log x ^ 2 / Real.sqrt x) :
    ‖u‖ ≤ 3*M^2 ∧ ‖v‖ ≤ 3*M^2 := by
  have hs : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hm' : M ≤ M^2 := le_self_pow₀ hm (by decide)
  have hw := he.trans (div_le_self (by positivity) hs)
  have hu := norm_sub_norm_le u v
  constructor <;> linarith only [hw,hu,hb,hm',pow_le_pow_left₀ hl0 hl 2,hm]

lemma weighted_mix (A B M x p : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 < p)
    (h : |Real.sqrt A - Real.sqrt B| ^ 2 ≤ 144 * M^8 / x * p^3) :
    A/p^3 ≤ 2 * (B/p^3) + 288*M^8/x ∧ B/p^3 ≤ 2 * (A/p^3) + 288*M^8/x := by
  obtain ⟨h1,h2⟩ := mix _ _ _ ha hb h
  constructor <;> rw [← mul_div_assoc,div_le_iff₀ (by positivity),add_mul,
    div_mul_cancel₀ _ (by positivity),show 288 * M^8 / x * p^3 =
      2*(144*M^8/x*p^3) by ring] <;> assumption

set_option maxHeartbeats 500000 in
lemma transfer (x M : ℝ) (q : ℕ) (hx : 3 ≤ x) (hq : 0 < q) (hqx : (q:ℝ) ≤ x)
    (hm : 1 ≤ M) (hl : Real.log x ≤ M) (hb : ∀ χ, ‖b x q χ‖ ≤ M) :
    wt x z q ≤ 2 * wt x b q + 288 * M^8 / x ∧
    wt x b q ≤ 2 * wt x z q + 288 * M^8 / x := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < x := by linarith
  have hm0 : 0 ≤ M := by linarith
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hh (χ : Char q) : ‖z x q χ‖ ≤ 3*M^2 ∧ ‖b x q χ‖ ≤ 3*M^2 :=
    both_coeff _ _ x M hx hm hl (hb χ) (EhG4.coeff_diff x χ hx hqx)
  have hdiff :
      |Real.sqrt (H q (z x q)) - Real.sqrt (H q (b x q))| ^ 2 ≤
        16 * (q.totient:ℝ)^3 * (3*M^2)^2 * Real.log x^4 / x :=
    Conjectures.EhMomentFrontier.EhR4G4 x (3*M^2) q hx hqx (by positivity) hh
  have hnew : |Real.sqrt (H q (z x q)) - Real.sqrt (H q (b x q))| ^ 2 ≤
      144 * M^8 / x * (q.totient:ℝ)^3 := by
    refine hdiff.trans ?_
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hp.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl 4) (by positivity :
      0 ≤ 16 * (q.totient:ℝ)^3 * (3*M^2)^2)).trans (le_of_eq (by ring))
  exact weighted_mix _ _ M x q.totient (H_nn _ _) (H_nn _ _) hφ hnew

lemma shell_diff (x M : ℝ) (D : ℕ) (hx : 3 ≤ x) (hDx : (D:ℝ) ≤ x)
    (hm : 1 ≤ M) (hl : Real.log x ≤ M) (hb : ∀ q ∈ Icc 1 D, ∀ χ, ‖b x q χ‖ ≤ M) :
    shell x z D ≤ 2 * shell x b D + 288 * M^8 ∧
    shell x b D ≤ 2 * shell x z D + 288 * M^8 := by
  have e (q : ℕ) (hq : q ∈ Ioc (D/2) D) := transfer x M q hx
    (show 0 < q by obtain ⟨h,_⟩ := mem_Ioc.mp hq; omega)
    ((Nat.cast_le.mpr (mem_Ioc.mp hq).2).trans hDx) hm hl
    (hb q (mem_Icc.mpr ⟨by obtain ⟨h,_⟩ := mem_Ioc.mp hq; omega,(mem_Ioc.mp hq).2⟩))
  have h1 : 0 < x := by linarith
  have he : (∑ _q ∈ Ioc (D/2) D, 288 * M^8 / x) ≤ 288 * M^8 := by
    rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans hDx)
      (by positivity : 0 ≤ 288 * M^8 / x)).trans ?_
    rw [mul_div_cancel₀ _ h1.ne']
  unfold shell
  constructor
  · refine (sum_le_sum fun q hq => (e q hq).1).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl he
  · refine (sum_le_sum fun q hq => (e q hq).2).trans ?_
    rw [sum_add_distrib,← mul_sum]
    exact add_le_add le_rfl he

def totientHyp := ∀ q : ℕ, 0 < q → q ≤ (q.primeFactors.card + 1) * q.totient

lemma lower_phi (hφ : totientHyp) (M : ℝ) (D q : ℕ) (hq : q ∈ Ioc (D/2) D)
    (hm : 1 ≤ M) (hl : Real.log D ≤ M) : (D:ℝ) ≤ 6 * M * q.totient := by
  obtain ⟨hq1,hq2⟩ := mem_Ioc.mp hq
  have hq0 : 0 < q := by omega
  have he : 2 ^ q.primeFactors.card ≤ D := by
    calc
      _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
        prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ _ := (Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)).trans hq2
  have hl' := (Real.log_le_log (by positivity : (0:ℝ) < 2^q.primeFactors.card)
    (by exact_mod_cast he : (2:ℝ)^q.primeFactors.card ≤ D)).trans hl
  rw [Real.log_pow] at hl'
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have hc : (q.primeFactors.card:ℝ) + 1 ≤ 3*M := by
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) q.primeFactors.card)]
  have hh : (q:ℝ) ≤ ((q.primeFactors.card:ℝ)+1) * q.totient := by exact_mod_cast hφ q hq0
  have hd : (D:ℝ) ≤ 2*q := by exact_mod_cast (show D ≤ 2*q by omega)
  linarith only [hd,hh,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) q.totient)]

lemma shell_upper (hφ : totientHyp) (x M : ℝ) (D : ℕ) (hD : 0 < D)
    (hm : 1 ≤ M) (hl : Real.log D ≤ M) (hf : F x D ≤ M * (D:ℝ)^3) :
    shell x b D ≤ 216*M^4 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (D:ℝ)^3)
  have hm0 : 0 ≤ M := by linarith
  calc
    _ ≤ (6*M)^3 * F x D := by
      unfold shell F
      rw [mul_sum,mul_sum]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun q => (6*M)^3 * H q (b x q))
        (show Ioc (D/2) D ⊆ Icc 1 D from fun q hq => by
          obtain ⟨h1,h2⟩ := mem_Ioc.mp hq
          exact mem_Icc.mpr ⟨by omega,h2⟩)
        (fun _ _ _ => mul_nonneg (by positivity) (H_nn _ _)))
      refine sum_le_sum fun q hq => ?_
      have hq0 : 0 < q := by obtain ⟨h,_⟩ := mem_Ioc.mp hq; omega
      have hφ0 : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
      rw [wt,← mul_div_assoc,div_le_iff₀ (by positivity),mul_right_comm ((6*M)^3)]
      have he := pow_le_pow_left₀ (by positivity) (lower_phi hφ M D q hq hm hl) 3
      rw [mul_pow] at he
      exact mul_le_mul_of_nonneg_right he (H_nn _ _)
    _ ≤ (6*M)^3 * (M * (D:ℝ)^3) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

lemma F_upper (x E : ℝ) (D : ℕ) (he : 0 ≤ E)
    (hs : ∀ t : ℕ, 0 < t → t ≤ D → shell x b t ≤ E) :
    F x D ≤ 2 * E * (D:ℝ)^3 := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    by_cases hD : 0 < D
    · have hrec := ih (D/2) (Nat.div_lt_self hD (by decide))
        (fun t ht htd => hs t ht (htd.trans (Nat.div_le_self _ _)))
      have hd : (↑(D/2 : ℕ):ℝ) ≤ D/2 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self D 2
      have hpart : ∑ q ∈ Ioc (D/2) D, H q (b x q) ≤ (D:ℝ)^3 * E := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs D hD le_rfl) (by positivity :
          0 ≤ (D:ℝ)^3))
        unfold shell
        rw [mul_sum]
        refine sum_le_sum fun q hq => ?_
        obtain ⟨h1,h2⟩ := mem_Ioc.mp hq
        have hφ0 : (0:ℝ) < q.totient := by
          exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
        have hφ : (q.totient:ℝ) ≤ D := Nat.cast_le.mpr ((Nat.totient_le _).trans h2)
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hφ 3)
          (show 0 ≤ wt x b q from div_nonneg (H_nn _ _) (by positivity)))
        rw [wt,mul_div_cancel₀ _ (by positivity)]
      have split : F x D = F x (D/2) + ∑ q ∈ Ioc (D/2) D, H q (b x q) := by
        have hu : Icc 1 D = Icc 1 (D/2) ∪ Ioc (D/2) D := by
          ext q
          simp only [mem_union,mem_Icc,mem_Ioc]
          omega
        have hj : Disjoint (Icc 1 (D/2)) (Ioc (D/2) D) := by
          refine disjoint_left.mpr fun q hq hq' => ?_
          exact (mem_Ioc.mp hq').1.not_ge (mem_Icc.mp hq).2
        unfold F
        rw [hu,sum_union hj]
      rw [split]
      linarith only [hrec,hpart,mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hd 3) (by positivity : 0 ≤ 2*E),
        show 0 ≤ E * (D:ℝ)^3 by positivity]
    · have hz : D = 0 := by omega
      simp [hz,F]

end
end ConductorCut

namespace ConductorCut
noncomputable section

open Filter

def unitScale (_ : ℕ) : ℝ := 1
def cube (D : ℕ) : ℝ := (D:ℝ)^3

def Available (θ : ℝ) :=
  ∃ C B : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ q ∈ Icc 1 ⌊x ^ θ⌋₊, ∀ χ, ‖b x q χ‖ ≤ C * Real.log x ^ B

def Guard (θ : ℝ) (U : ℝ → ℕ → ℝ) (s : ℕ → ℝ) :=
  ∃ C B : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ D : ℕ, 0 < D → D ≤ ⌊x ^ θ⌋₊ →
      U x D ≤ C * s D * Real.log x ^ B

lemma propagate {θ : ℝ} (ht : θ < 2/3) (hc : Available θ)
    (U V : ℝ → ℕ → ℝ) (s t : ℕ → ℝ) (hs : ∀ d, 0 ≤ s d)
    (step : ∀ (x M : ℝ) (D : ℕ), 3 ≤ x → (D:ℝ) ≤ x → 0 < D →
      inputs x M D → 1 + Real.log x ≤ M →
      (∀ d : ℕ, 0 < d → d ≤ D → U x d ≤ M * s d) →
        V x D ≤ 10000 * M^13 * t D) :
    Guard θ U s → Guard θ V t := by
  rintro ⟨C,B,hC,hU⟩
  obtain ⟨A,R,hA,hb⟩ := hc
  let K := 2 + C + A
  let L := max 1 (max B R)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨10000*K^13,L*(13:ℕ),by positivity,?_⟩
  filter_upwards [hb,hU,eventually_ge_atTop (3:ℝ),eventually_ge_atTop (Real.exp 1)]
    with x hb' hU' hx hexp
  intro D hD hDx
  have hp : 0 < x := by linarith
  have hxD : (D:ℝ) ≤ x := by
    refine ((Nat.le_floor_iff (by positivity : 0 ≤ x^θ)).mp hDx).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith)
      (show θ ≤ 1 by linarith)
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  let W := Real.log x ^ L
  let M := K * W
  have hw : Real.log x ≤ W := by
    simpa using Real.rpow_le_rpow_of_exponent_le hl (show 1 ≤ L from le_max_left _ _)
  have hw0 : 0 ≤ W := by linarith
  have hcm := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (show B ≤ L from
      (le_max_left B R).trans (le_max_right 1 _))) hC.le
  have ham := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hl (show R ≤ L from
      (le_max_right B R).trans (le_max_right 1 _))) hA.le
  have hcm' : C * Real.log x ^ B ≤ M := by
    exact hcm.trans (mul_le_mul_of_nonneg_right (show C ≤ K by unfold K; linarith) hw0)
  have ham' : A * Real.log x ^ R ≤ M := by
    exact ham.trans (mul_le_mul_of_nonneg_right (show A ≤ K by unfold K; linarith) hw0)
  have hm : 1 + Real.log x ≤ M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2 ≤ K by unfold K; linarith) hw0)
    linarith
  have hi : inputs x M D :=
    ⟨(add_le_add le_rfl (Real.log_le_log (by positivity) hxD)).trans hm,
      fun q hq χ => (hb' q (Icc_subset_Icc_right hDx hq) χ).trans ham'⟩
  refine le_trans (step x M D hx hxD hD hi hm ?_) ?_
  · intro d hd hdD
    refine (hU' d hd (hdD.trans hDx)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hcm' (hs d)
  · unfold M W
    rw [Real.rpow_mul (by linarith : 0 ≤ Real.log x),Real.rpow_natCast,mul_pow]
    exact le_of_eq (by ring)

lemma bridge (θ : ℝ) (ht : θ < 2/3) (hc : Available θ) (hφ : totientHyp) :
    (Guard θ (fun x => shell x z) unitScale ↔ Guard θ F cube) ∧
    (Guard θ F cube ↔ Guard θ S cube) := by
  have hcube (d : ℕ) : 0 ≤ cube d := by unfold cube; positivity
  refine ⟨⟨propagate ht hc _ _ _ _ (fun _ => zero_le_one) ?_,
    propagate ht hc _ _ _ _ hcube ?_⟩,
    ⟨propagate ht hc _ _ _ _ hcube (fun x M D _ _ hd hi _ => F_to_S x M D hd hi),
      propagate ht hc _ _ _ _ hcube (fun x M D _ _ hd hi _ => S_to_F x M D hd hi)⟩⟩
  · intro x M D hx hDx hD hi hlog hu
    have hm := hi.low hD
    have hm0 : 0 ≤ M := by linarith
    have hs (d : ℕ) (hd : 0 < d) (hdD : d ≤ D) : shell x b d ≤ 290*M^13 := by
      have hh := (shell_diff x M d hx ((Nat.cast_le.mpr hdD).trans hDx)
        hm (by linarith) (hi.less hd hdD).2).2
      have hu' : shell x z d ≤ M := by simpa only [unitScale,mul_one] using hu d hd hdD
      linarith only [hh,hu',show M ≤ M^13 from le_self_pow₀ hm (by decide),
        pow_le_pow_right₀ hm (by decide : 8 ≤ 13)]
    refine (F_upper x _ D (by positivity) hs).trans ?_
    apply mul_le_mul_of_nonneg_right _ (hcube D)
    linarith only [show 0 ≤ M^13 by positivity]
  · intro x M D hx hDx hD hi hlog hu
    have hm := hi.low hD
    have hm0 : 0 ≤ M := by linarith
    have hh := (shell_diff x M D hx hDx hm (by linarith) hi.2).1
    have h' := shell_upper hφ x M D hD hm (by linarith [hi.1]) (hu D hD le_rfl)
    rw [unitScale,mul_one]
    linarith only [hh,h',pow_le_pow_right₀ hm (by decide : 4 ≤ 13),
      pow_le_pow_right₀ hm (by decide : 8 ≤ 13),show 0 ≤ M^13 by positivity]

end
end ConductorCut

open ConductorCut

set_option maxHeartbeats 1000000 in
theorem Conjectures.EhMomentFrontier.EhR4G6 : (
by
  classical
  exact ∀ θ : ℝ, 0 < θ → θ < 2/3 →
    let good := fun (u : ℝ → ℕ → ℝ) =>
      ∃ C B : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
        ∀ D : ℕ, 0 < D → D ≤ ⌊x ^ θ⌋₊ →
          u x D ≤ C * (D : ℝ) ^ 3 * Real.log x ^ B
    let data := fun (x : ℝ) =>
      let z := fun (r : ℕ) (ρ : DirichletCharacter ℂ r) =>
        ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (ArithmeticFunction.vonMangoldt n : ℂ) * ρ (n : ZMod r)) -
          (if ρ = 1 then (x : ℂ) else 0)) / (Real.sqrt x : ℂ)
      let b := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
        z χ.conductor χ.primitiveCharacter
      let H := fun (q : ℕ) (v : DirichletCharacter ℂ q → ℂ) =>
        ∑ ξ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
          Complex.normSq (∑ χ : DirichletCharacter ℂ q, v (ξ * χ) * star (v χ))
      let F := fun (t : ℕ) => ∑ q ∈ Finset.Icc 1 t, H q (b q)
      let S := fun (D : ℕ) =>
        ∑ q ∈ Finset.Icc 1 D,
          ∑ α : DirichletCharacter ℂ q, ∑ β : DirichletCharacter ℂ q,
          ∑ γ : DirichletCharacter ℂ q, ∑ δ : DirichletCharacter ℂ q,
            if D ^ 3 < q ^ 4 ∧ α * β = γ * δ ∧ α * β ≠ 1 ∧
              α ≠ β ∧ α ≠ γ ∧ α ≠ δ ∧ β ≠ γ ∧ β ≠ δ ∧ γ ≠ δ ∧
              α * γ ≠ 1 ∧ α * δ ≠ 1 ∧
              β * γ ≠ 1 ∧ β * δ ≠ 1 ∧
              Nat.lcm (Nat.lcm α.conductor β.conductor)
                (Nat.lcm γ.conductor δ.conductor) = q ∧
              D ^ 2 < α.conductor ^ 3 ∧ D ^ 2 < β.conductor ^ 3 ∧
              D ^ 2 < γ.conductor ^ 3 ∧ D ^ 2 < δ.conductor ^ 3 then
              (b q α * b q β * star (b q γ * b q δ)).re else 0
      let R := fun N : ℕ =>
        let G := fun q : ℕ => (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)
        let e := fun (q a : ℕ) =>
          ((∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, if n  %  q = a  %  q then
            ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)) ^ 2 / x
        ∑ q ∈ Finset.Ioc (N/2) N,
          (∑ a ∈ G q, ∑ c ∈ G q, (e q a - e q c) ^ 2) / (2 * (q.totient : ℝ))
      (b, F, S, R)
    (∃ C₀ B₀ : ℝ, 0 < C₀ ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ q ∈ Finset.Icc 1 ⌊x ^ θ⌋₊, ∀ χ : DirichletCharacter ℂ q,
        ‖(data x).1 q χ‖ ≤ C₀ * Real.log x ^ B₀) →
    let shell := ∃ C B : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ N : ℕ, 0 < N → N ≤ ⌊x ^ θ⌋₊ →
        (data x).2.2.2 N ≤ C * Real.log x ^ B
    (shell ↔ good (fun x => (data x).2.1)) ∧
    (good (fun x => (data x).2.1) ↔ good (fun x => (data x).2.2.1))) := by
  classical
  intro θ _ hθ good data hc sh
  have hR (x : ℝ) (hx : 0 < x) (N : ℕ) :
      (data x).2.2.2 N = ConductorCut.shell x z N := by
    dsimp only [data,ConductorCut.shell]
    apply Finset.sum_congr rfl
    intro q hq
    have hq0 : 0 < q := by
      have := (Finset.mem_Ioc.mp hq).1
      omega
    let _ : NeZero q := ⟨hq0.ne'⟩
    exact (Conjectures.EhMomentFrontier.EhR4G1 x q hx).1
  have hsh : sh ↔ Guard θ (fun x => ConductorCut.shell x z) unitScale := by
    constructor
    · rintro ⟨C,B,hC,h⟩
      refine ⟨C,B,hC,?_⟩
      filter_upwards [h,Filter.eventually_gt_atTop (0:ℝ)] with x hu hx
      intro N hN hNx
      rw [← hR x hx N,unitScale,mul_one]
      exact hu N hN hNx
    · rintro ⟨C,B,hC,h⟩
      refine ⟨C,B,hC,?_⟩
      filter_upwards [h,Filter.eventually_gt_atTop (0:ℝ)] with x hu hx
      intro N hN hNx
      rw [hR x hx N]
      simpa only [unitScale,mul_one] using hu N hN hNx
  have h := bridge θ hθ hc Conjectures.EhMomentFrontier.EhTotientLowerPrimeFactors
  exact ⟨hsh.trans h.1,h.2⟩
