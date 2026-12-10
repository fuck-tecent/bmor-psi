import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared1
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared2
import Conjectures.Goldbach.B33SmallMarkerSignedResidual.Shared3

section

namespace B33BalancedSquare
open Finset B33SignedSquare B33RowMass
noncomputable section

theorem sum_term_eq (n lo hi U p q : ℕ) (hp : 0 < p) :
    ∑ i ∈ grid U, term n lo hi (p,q) i =
      B33BoxRows.row n lo hi U p q -
      B33IntervalMain.densityLength n lo hi p q * B33PrimeRowKernel.rowKernel U n p q := by
  have hS : Ioc 0 U = Icc 1 U := by ext x; simp only [mem_Ioc,mem_Icc]; omega
  have hs : B33BoxDensity.span n p q lo hi lo hi = B33IntervalMain.width n lo hi p q := by
    unfold B33BoxDensity.span B33IntervalMain.width
    push_cast
    apply max_comm
  rw [B33BoxSymmetry.span_to_mass _ _ _ _ _ _ _ hp] at hs
  rw [show (∑ i ∈ grid U,term n lo hi (p,q) i) =
    ∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc 0 U, term n lo hi (p,q) (d,e) from
    Finset.sum_product _ _ (term n lo hi (p,q)),hS]
  unfold B33BoxRows.row B33PrimeRowKernel.rowKernel
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e he
  dsimp [term,B33BoxSymmetry.discrepancy,B33BoxSymmetry.density,B33IntervalMain.densityLength]
  rw [← hs,Nat.mul_comm d p,Nat.mul_comm e q]
  split <;> ring

theorem collision_budget (n lo hi U T : ℕ) (S : Finset Pair) (R : ℝ)
    (hS : ∀ j ∈ S, j.1.Prime ∧ j.2.Prime ∧ j.1 ≠ j.2 ∧ U < j.1 ∧ U < j.2 ∧
      (n:ℝ)/((j.1:ℝ)*j.2) ≤ R)
    (hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T) :
    let W := ∑ j ∈ S, primeWeight j
    let X := term n lo hi
    (∑ j ∈ S,primeWeight j*(∑ i ∈ grid U,X j i))^2 ≤
      W*(∑ j ∈ S,primeWeight j * off U (X j)) +
      6*(U:ℝ)*W^2*((1+R)*(T:ℝ)^2 + R*(harmonicSum U)^3) := by
  dsimp only
  have hw (j : Pair) : 0 ≤ primeWeight j :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hH : 0 ≤ harmonicSum U := sum_nonneg fun _ _ => by positivity
  let K := (1+R)*(T:ℝ)^2+R*(harmonicSum U)^3
  have hh : (∑ j ∈ S, primeWeight j * ∑ i ∈ grid U, |term n lo hi j i|) ≤
      (∑ j ∈ S,primeWeight j)*K := by
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨hp,hq,hpq,hpU,hqU,hR⟩ := hS j hj
    apply mul_le_mul_of_nonneg_left _ (hw j)
    apply (mass_bound n j.1 j.2 lo hi U T hp hq hpq hpU hqU hT).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hR]) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hR (pow_nonneg hH _))
  have hs := signed_square n lo hi U S (fun j hj => ⟨(hS j hj).1.pos,(hS j hj).2.1.pos⟩)
  apply hs.trans
  calc
    _ ≤ (∑ j ∈ S,primeWeight j)*((∑ j ∈ S,primeWeight j*off U (term n lo hi j))+
          6*(U:ℝ)*((∑ j ∈ S,primeWeight j)*K)) := by
      apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun j _ => hw j)
      linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 6*(U:ℝ))]
    _ = _ := by dsimp [K]; ring

theorem critical_cost {x C U W R A H : ℝ} (hx : 1 ≤ x) (hC : 1 ≤ C)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (hA : 0 ≤ A) (hH : 0 ≤ H) (hR : 0 ≤ R)
    (u : U ≤ x^(1/16:ℝ)) (w : W ≤ C*x^(59/64:ℝ)) (r : R ≤ C*x^(5/64:ℝ))
    (m : A+H ≤ C*x^(1/256:ℝ)) :
    6*U*W^2*((1+R)*A+R*H) ≤ 12*C^4*x^(509/256:ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hC₀ : 0 ≤ C := by linarith
  have hOne : 1 ≤ C*x^(5/64:ℝ) := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hx (by norm_num))
  have hsum : (1+R)*A+R*H ≤ (2*C*x^(5/64:ℝ))*(C*x^(1/256:ℝ)) := calc
    _ ≤ (1+R)*(A+H) := by nlinarith
    _ ≤ _ := mul_le_mul (by linarith only [r,hOne]) m (by positivity) (by positivity)
  calc
    _ ≤ 6*x^(1/16:ℝ)*(C*x^(59/64:ℝ))^2*((2*C*x^(5/64:ℝ))*(C*x^(1/256:ℝ))) := by
      gcongr
    _ = 12*C^4*(x^(1/16:ℝ)*x^(59/64:ℝ)*x^(59/64:ℝ)*x^(5/64:ℝ)*x^(1/256:ℝ)) := by ring
    _ = _ := by simp only [← Real.rpow_add hx₀]; norm_num

theorem enlarge_square (S A : Finset Pair) (B : Pair → ℝ) (L : ℝ)
    (hSA : S ⊆ A) (hw : ∀ j ∈ S, primeWeight j ≤ L) (hL : 0 ≤ L) :
    (∑ j ∈ S,primeWeight j*B j)^2 ≤ (∑ j ∈ S,primeWeight j)*L*(∑ j ∈ A,(B j)^2) := by
  have hw₀ (j : Pair) : 0 ≤ primeWeight j :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hh := sum_sq_le_sum_mul_sum_of_sq_le_mul S (r := fun j => primeWeight j * B j)
    (f := primeWeight) (g := fun j => primeWeight j*(B j)^2) (fun j _ => hw₀ j)
    (fun j _ => mul_nonneg (hw₀ j) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
  rw [mul_assoc]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun j _ => hw₀ j)
  calc
    _ ≤ ∑ j ∈ S,L*(B j)^2 := sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hw j hj) (sq_nonneg _)
    _ ≤ ∑ j ∈ A,L*(B j)^2 := sum_le_sum_of_subset_of_nonneg hSA (fun j _ _ => mul_nonneg hL (sq_nonneg _))
    _ = _ := (mul_sum ..).symm

end
end B33BalancedSquare

end

section

namespace B33ArithmeticSupport
open Finset Real ArithmeticFunction
noncomputable section

def divisorsIn (m lo hi U A B : ℕ) : Finset ℕ :=
  m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U < m / a ∧ a ≤ A ∧ m / a ≤ B)

def coeff (m lo hi U A B : ℕ) : ℝ :=
  ∑ a ∈ divisorsIn m lo hi U A B,
    ∑ d ∈ a.divisors.filter (fun d => d ≤ U),
      -((moebius d:ℤ):ℝ)*vonMangoldt (m / a)

theorem coeff_eq_zero_of_support {m lo hi U A B : ℕ} (h : A * B < m) :
    coeff m lo hi U A B=0 := by
  unfold coeff
  apply sum_eq_zero
  intro a ha
  obtain ⟨had,hcond⟩ := mem_filter.mp ha
  obtain ⟨hdvd,hm0⟩ := Nat.mem_divisors.mp had
  have hp : a*(m / a)=m := Nat.mul_div_cancel' hdvd
  have hbound : a*(m / a) ≤ A*B := Nat.mul_le_mul hcond.2.2.2.1 hcond.2.2.2.2
  omega

theorem vonMangoldt_div_le {m n a : ℕ} (hm : 0 < m) (hmn : m ≤ n) (ha : a∈m.divisors) :
    vonMangoldt (m / a) ≤ Real.log n := by
  have ha0 := Nat.pos_of_mem_divisors ha
  have had := (Nat.mem_divisors.mp ha).1
  have hq0 : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm had) ha0
  have hqn : m / a ≤ n := (Nat.div_le_self m a).trans hmn
  exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hq0) (by exact_mod_cast hqn))

theorem coeff_bound {m n lo hi U A B : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    |coeff m lo hi U A B|  ≤  (m.divisors.card:ℝ)^2*Real.log n := by
  have hm0 : m≠0 := by omega
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have houter : (divisorsIn m lo hi U A B).card ≤ m.divisors.card := card_filter_le _ _
  unfold coeff
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _  ≤  ∑ a ∈ divisorsIn m lo hi U A B,(m.divisors.card:ℝ)*Real.log n := by
      apply sum_le_sum
      intro a ha
      have had := (mem_filter.mp ha).1
      have hadvd := (Nat.mem_divisors.mp had).1
      have hcard : (a.divisors.filter (fun d => d ≤ U)).card ≤ m.divisors.card :=
        (card_filter_le _ _).trans (card_le_card (Nat.divisors_subset_of_dvd hm0 hadvd))
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _  ≤  ∑ d ∈ a.divisors.filter (fun d => d ≤ U),Real.log n := by
          apply sum_le_sum
          intro d hd
          rw [abs_mul,abs_neg,abs_of_nonneg vonMangoldt_nonneg]
          have hmub := B33Kernel.moebius_abs_le d
          calc
            _  ≤  1*vonMangoldt (m / a) := mul_le_mul_of_nonneg_right hmub vonMangoldt_nonneg
            _  ≤  _ := by simpa using vonMangoldt_div_le hm hmn had
        _  ≤  (m.divisors.card:ℝ)*Real.log n := by
          simp only [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hl
    _  ≤  (m.divisors.card:ℝ)^2*Real.log n := by
      simp only [sum_const,nsmul_eq_mul]
      have hb := mul_le_mul_of_nonneg_right (by exact_mod_cast houter :
        ((divisorsIn m lo hi U A B).card:ℝ) ≤ m.divisors.card)
        (mul_nonneg (Nat.cast_nonneg m.divisors.card) hl)
      convert hb using 1 <;> ring

theorem divisor_growth_512 : ∃ C : ℝ,1 ≤ C ∧ ∀ n : ℕ,0 < n →
    (n.divisors.card:ℝ) ≤ C*(n:ℝ)^(1/512:ℝ) := by
  obtain ⟨C,hC,hdiv⟩ := B33Input.HalfW.divisorPower 512 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n hn
  have hpow : ((n:ℝ)^(1/512:ℝ))^512 = n := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hc : C ≤ C^512 := le_self_pow₀ hC (by decide)
  have hb : (n.divisors.card:ℝ)^512 ≤ (C*(n:ℝ)^(1/512:ℝ))^512 := by
    rw [mul_pow,hpow]
    exact (hdiv n hn).trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n))
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 512≠0)).mp hb

theorem coeff_uniform_power : ∃ C : ℝ,1 ≤ C ∧ ∀ m n lo hi U A B : ℕ,
    0 < m → m ≤ n →
      |coeff m lo hi U A B| ≤ C^2*(n:ℝ)^(1/256:ℝ)*Real.log n := by
  obtain ⟨C,hC,hdiv⟩ := divisor_growth_512
  refine ⟨C,hC,?_⟩
  intro m n lo hi U A B hm hmn
  have hc0 : 0 ≤ C := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hmono : (m:ℝ)^(1/512:ℝ) ≤ (n:ℝ)^(1/512:ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) (by norm_num)
  have ht := (hdiv m hm).trans (mul_le_mul_of_nonneg_left hmono hc0)
  have hs : (C*(n:ℝ)^(1/512:ℝ))^2=C^2*(n:ℝ)^(1/256:ℝ) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg m.divisors.card) ht 2
  rw [hs] at hsq
  exact (coeff_bound hm hmn).trans (mul_le_mul_of_nonneg_right hsq hl)

end
end B33ArithmeticSupport

end

section

namespace B33CriticalSquare
open Finset ArithmeticFunction B33SignedSquare B33BalancedSquare B33RowMass
noncomputable section

def bigX (n : ℕ) := (n:ℝ)^(59/128:ℝ)
def scale (n : ℕ) (j : Pair) : Prop :=
  j.1.Prime ∧ j.2.Prime ∧ j.1 ≠ j.2 ∧ B33RHKernelMain.U n < j.1 ∧ B33RHKernelMain.U n < j.2 ∧
  bigX n/2 ≤ j.1 ∧ (j.1:ℝ) ≤ bigX n ∧ bigX n/2 ≤ j.2 ∧ (j.2:ℝ) ≤ bigX n

private theorem prime_mass (n : ℕ) (S : Finset Pair) (hS : ∀ j ∈ S, scale n j) :
    ∑ j ∈ S, primeWeight j ≤ (Real.log 4+4)^2*(n:ℝ)^(59/64:ℝ) := by
  let I := Icc 1 ⌊bigX n⌋₊
  have hsub : S ⊆ I.product I := by
    intro j hj
    obtain ⟨hp,hq,_,_,_,_,ha,_,hb⟩ := hS j hj
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor ha⟩,
      mem_Icc.mpr ⟨hq.pos,Nat.le_floor hb⟩⟩
  have hW := B33BoxRows.mass_bound ⌊bigX n⌋₊ I (by rfl)
  have hK : 0 ≤ Real.log 4+4 := by positivity
  have hlim := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ bigX n by unfold bigX; positivity)) hK
  calc
    _ ≤ ∑ j ∈ I.product I,primeWeight j := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
    _ = (∑ p ∈ I,vonMangoldt p)^2 := by
      rw [show (∑ j ∈ I.product I,primeWeight j) = ∑ p ∈ I,∑ q ∈ I,primeWeight (p,q)
        from sum_product _ _ primeWeight, sq, sum_mul_sum]
      rfl
    _ ≤ ((Real.log 4+4)*bigX n)^2 := pow_le_pow_left₀ (sum_nonneg (fun _ _ => vonMangoldt_nonneg))
      (hW.trans hlim) 2
    _ = _ := by unfold bigX; rw [mul_pow,← Real.rpow_natCast ((n:ℝ)^(59/128:ℝ)),
        ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num

private theorem ratio {n : ℕ} (hn : 1 ≤ n) {j : Pair} (hj : scale n j) :
    (n:ℝ)/((j.1:ℝ)*j.2) ≤ 4*(n:ℝ)^(5/64:ℝ) := by
  obtain ⟨hp,hq,_,_,_,ha,_,hb,_⟩ := hj
  have hx : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp' : (0:ℝ) < j.1 := by exact_mod_cast hp.pos
  have hq' : (0:ℝ) < j.2 := by exact_mod_cast hq.pos
  have hX : 0 ≤ bigX n := by unfold bigX; positivity
  apply (div_le_iff₀ (mul_pos hp' hq')).mpr
  have hh := mul_le_mul ha hb (by linarith : 0 ≤ bigX n/2) hp'.le
  have hid : (4*(n:ℝ)^(5/64:ℝ))*(bigX n/2*(bigX n/2)) = n := by
    unfold bigX
    calc
      _ = (n:ℝ)^(5/64:ℝ)*(n:ℝ)^(59/128:ℝ)*(n:ℝ)^(59/128:ℝ) := by ring
      _ = n := by rw [← Real.rpow_add hx,← Real.rpow_add hx]; norm_num
  exact hid.ge.trans (mul_le_mul_of_nonneg_left hh (by positivity))

private theorem harmonic_bound (n u : ℕ) (hn : 1 ≤ n) (hu : u ≤ n) :
    (harmonicSum u)^3 ≤ (769:ℝ)^3 * (n:ℝ)^(1/256:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := harmonic_le_one_add_log n
  have hsum : harmonicSum u ≤ 1+Real.log n := by
    unfold harmonicSum
    have hs : Ioc 0 u ⊆ Icc 1 n := by
      intro k hk
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hk
      exact mem_Icc.mpr ⟨h₁,h₂.trans hu⟩
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using h
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (by norm_num : (0:ℝ)<1/768)
  have hone := Real.one_le_rpow hn' (by norm_num : (0:ℝ)≤1/768)
  have hs : harmonicSum u ≤ 769*(n:ℝ)^(1/768:ℝ) := by linarith
  apply (pow_le_pow_left₀ (show 0 ≤ harmonicSum u from sum_nonneg fun _ _ => by positivity) hs 3).trans_eq
  rw [mul_pow, ← Real.rpow_natCast ((n:ℝ)^(1/768:ℝ)), ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem critical_square :
    ∃ K : ℝ, 0 < K ∧ ∀ n lo hi : ℕ, 1 ≤ n → hi ≤ n → ∀ S : Finset Pair,
      (∀ j ∈ S, scale n j) →
      let u := B33RHKernelMain.U n
      let X := term n lo hi
      (∑ j ∈ S,primeWeight j*(∑ i ∈ grid u,X j i))^2 ≤
        (∑ j ∈ S,primeWeight j)*(∑ j ∈ S,primeWeight j * off u (X j)) +
        K*(n:ℝ)^(509/256:ℝ) := by
  obtain ⟨D,hD,hτ⟩ := B33ArithmeticSupport.divisor_growth_512
  let C := max 4 (max ((Real.log 4+4)^2) (D^2+(769:ℝ)^3))
  have hC4 : 4 ≤ C := le_max_left _ _
  have hCW : (Real.log 4+4)^2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCM : D^2+(769:ℝ)^3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨12*C^4,by positivity,?_⟩
  intro n lo hi hn hhi S hS
  let u := B33RHKernelMain.U n
  let T := ⌊D*(n:ℝ)^(1/512:ℝ)⌋₊
  let R := 4*(n:ℝ)^(5/64:ℝ)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : (u:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hun : u ≤ n := by exact_mod_cast hu.trans (Real.rpow_le_self_of_one_le hn' (by norm_num))
  have hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T := by
    intro k hk hkh
    apply Nat.le_floor
    apply (hτ k hk).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg k)
      (by exact_mod_cast hkh.trans hhi) (by norm_num)) (by linarith)
  have ht : (T:ℝ)^2 ≤ D^2*(n:ℝ)^(1/256:ℝ) := by
    have hDf : (T:ℝ) ≤ D*(n:ℝ)^(1/512:ℝ) := Nat.floor_le (by positivity)
    apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hDf 2).trans_eq
    rw [mul_pow,← Real.rpow_natCast ((n:ℝ)^(1/512:ℝ)),← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hW := prime_mass n S hS
  have hm := collision_budget n lo hi u T S R (fun j hj =>
    ⟨(hS j hj).1,(hS j hj).2.1,(hS j hj).2.2.1,(hS j hj).2.2.2.1,(hS j hj).2.2.2.2.1,
      ratio hn (hS j hj)⟩) hT
  dsimp only at hm ⊢
  apply hm.trans
  suffices hc : 6*(u:ℝ)*(∑ j ∈ S,primeWeight j)^2*((1+R)*(T:ℝ)^2+R*(harmonicSum u)^3)
      ≤ 12*C^4*(n:ℝ)^(509/256:ℝ) by linarith only [hc]
  apply critical_cost hn' (by linarith) (Nat.cast_nonneg u)
    (sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg))
    (sq_nonneg _) (pow_nonneg (show 0 ≤ harmonicSum u from sum_nonneg fun _ _ => by positivity) _)
    (show 0 ≤ R by dsimp [R]; positivity) hu
  · exact hW.trans (mul_le_mul_of_nonneg_right hCW (by positivity))
  · exact mul_le_mul_of_nonneg_right hC4 (by positivity)
  · apply (add_le_add ht (harmonic_bound n u hn hun)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hCM (by positivity)

end
end B33CriticalSquare

end

section

namespace B33SquareShift
open Finset B33BoxCount B33PrimeRowKernel

theorem common_shift {n p q U d e f g lo hi : ℕ} {x y : ℤ × ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpU : U < p) (hqU : U < q)
    (hd : d ∈ Icc 1 U) (he : e ∈ Icc 1 U) (hf : f ∈ Icc 1 U) (hg : g ∈ Icc 1 U)
    (hx : x ∈ box n p q d e lo hi lo hi) (hy : y ∈ box n p q f g lo hi lo hi) :
    ∃ k : ℤ, y.1-x.1 = (q:ℤ)*k ∧ x.2-y.2 = (p:ℤ)*k ∧
      ((d.gcd f:ℕ):ℤ) ∣ k ∧ ((e.gcd g:ℕ):ℤ) ∣ k ∧
      (p:ℤ)*q*|k| ≤ n ∧ (k = 0 ↔ x = y) := by
  obtain ⟨hxbox,hxline,hxd,hxe⟩ := mem_filter.mp hx
  obtain ⟨hybox,hyline,hyf,hyg⟩ := mem_filter.mp hy
  have hline : (p:ℤ)*(y.1-x.1) = (q:ℤ)*(x.2-y.2) := by linarith only [hxline,hyline]
  have hcop := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hq hp).mpr hpq.symm)
  have hdk : (q:ℤ) ∣ (p:ℤ)*(y.1-x.1) := ⟨x.2-y.2,hline⟩
  obtain ⟨k,hk⟩ := hcop.dvd_of_dvd_mul_left hdk
  have hqz : (0:ℤ) < q := by exact_mod_cast hq.pos
  have hpz : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hb : x.2-y.2 = (p:ℤ)*k := by
    apply mul_left_cancel₀ hqz.ne'
    rw [← hline,hk]
    ring
  have gcd_shift {a b t : ℕ} {z z' : ℤ} (ht : t.Prime) (htU : U < t)
      (ha : a ∈ Icc 1 U) (hb' : b ∈ Icc 1 U) (hz : (a:ℤ) ∣ z) (hz' : (b:ℤ) ∣ z')
      (hh : z-z' = t*k) : ((a.gcd b:ℕ):ℤ) ∣ k := by
    have hpos := Nat.gcd_pos_of_pos_left b (mem_Icc.mp ha).1
    have hsmall := (Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.gcd_dvd_left a b)).trans (mem_Icc.mp ha).2
    have htc := Nat.isCoprime_iff_coprime.mpr (coprime_below ht htU hpos hsmall).symm
    apply htc.dvd_of_dvd_mul_left
    rw [← hh]
    exact dvd_sub ((show ((a.gcd b:ℕ):ℤ) ∣ (a:ℤ) by exact_mod_cast Nat.gcd_dvd_left a b).trans hz)
      ((show ((a.gcd b:ℕ):ℤ) ∣ (b:ℤ) by exact_mod_cast Nat.gcd_dvd_right a b).trans hz')
  have hkd := gcd_shift hq hqU hf hd hyf hxd hk
  rw [Nat.gcd_comm f d] at hkd
  refine ⟨k,hk,hb,hkd,gcd_shift hp hpU he hg hxe hyg hb,?_,?_⟩
  · obtain ⟨hx₁,hx₂⟩ := mem_product.mp hxbox
    obtain ⟨hy₁,hy₂⟩ := mem_product.mp hybox
    have hlo : (0:ℤ) ≤ lo := by exact_mod_cast Nat.zero_le lo
    have hxa := mul_nonneg hpz.le (hlo.trans (mem_Ioc.mp hx₁).1.le)
    have hya := mul_nonneg hpz.le (hlo.trans (mem_Ioc.mp hy₁).1.le)
    have hxb := mul_nonneg hqz.le (hlo.trans (mem_Ioc.mp hx₂).1.le)
    have hyb := mul_nonneg hqz.le (hlo.trans (mem_Ioc.mp hy₂).1.le)
    have hmass : (p:ℤ)*q*k = p*y.1-p*x.1 := by rw [mul_assoc,← hk]; ring
    rcases le_total 0 k with h|h
    · rw [abs_of_nonneg h,hmass]
      linarith
    · rw [abs_of_nonpos h,mul_neg,hmass]
      linarith
  · constructor
    · intro h
      rw [h,mul_zero] at hk hb
      exact Prod.ext (by linarith) (by linarith)
    · rintro rfl
      rw [sub_self] at hk
      exact (mul_eq_zero.mp hk.symm).resolve_left hqz.ne'

end B33SquareShift

end

section

namespace B33OffShortShift
open Finset ArithmeticFunction B33SignedSquare B33BoxCount
open scoped Classical
noncomputable section

abbrev Point := ℤ × ℤ
def hitLabels (U : ℕ) (x : Point) : Finset Pair :=
  (distinctGrid U).filter fun i => (i.1:ℤ) ∣ x.1 ∧ (i.2:ℤ) ∣ x.2

def sign (i : Pair) := (moebius i.1:ℝ)*(moebius i.2:ℝ)
def hitWeight (U : ℕ) (x y : Point) : ℝ :=
  ∑ i ∈ hitLabels U x, ∑ j ∈ hitLabels U y \ neighbors U i, sign i * sign j

def shifts (n lo hi p q H : ℕ) (x : Point) :=
  (box n p q 1 1 lo hi lo hi).filter fun y =>
    |(y.1-x.1)/(q:ℤ)| ≤ (H:ℤ)

def nearby (n lo hi U p q H : ℕ) : ℝ :=
  ∑ x ∈ box n p q 1 1 lo hi lo hi, ∑ y ∈ shifts n lo hi p q H x, hitWeight U x y

private theorem hitLabels_card {n lo hi p q U T : ℕ} {x : Point}
    (hx : x ∈ box n p q 1 1 lo hi lo hi)
    (hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T) :
    (hitLabels U x).card ≤ T^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨ha₀,ha₁⟩ := mem_Ioc.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_Ioc.mp hb
  have hxa : 0 < x.1 := lt_of_le_of_lt (Int.natCast_nonneg lo) ha₀
  have hxb : 0 < x.2 := lt_of_le_of_lt (Int.natCast_nonneg lo) hb₀
  let a := x.1.toNat
  let b := x.2.toNat
  have haZ : (a:ℤ) = x.1 := Int.toNat_of_nonneg hxa.le
  have hbZ : (b:ℤ) = x.2 := Int.toNat_of_nonneg hxb.le
  rw [← haZ] at hxa ha₁
  rw [← hbZ] at hxb hb₁
  have haN : 0 < a := by exact_mod_cast hxa
  have hbN : 0 < b := by exact_mod_cast hxb
  have hsub : hitLabels U x ⊆ a.divisors.product b.divisors := by
    intro i hi'
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi').2
    rw [← haZ] at h₁
    rw [← hbZ] at h₂
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨by exact_mod_cast h₁,haN.ne'⟩,
      Nat.mem_divisors.mpr ⟨by exact_mod_cast h₂,hbN.ne'⟩⟩
  exact (card_le_card hsub).trans ((Finset.card_product _ _).le.trans (by
    rw [sq]
    exact Nat.mul_le_mul (hT a haN (by exact_mod_cast ha₁)) (hT b hbN (by exact_mod_cast hb₁))))

private theorem hitWeight_bound {n lo hi p q U T : ℕ} {x y : Point}
    (hx : x ∈ box n p q 1 1 lo hi lo hi) (hy : y ∈ box n p q 1 1 lo hi lo hi)
    (hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T) :
    |hitWeight U x y| ≤ (T:ℝ)^4 := by
  have hsign (i : Pair) : |sign i| ≤ 1 := by
    unfold sign; rw [abs_mul]
    simpa using mul_le_mul (B33Kernel.moebius_abs_le i.1) (B33Kernel.moebius_abs_le i.2)
      (abs_nonneg _) zero_le_one
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ hitLabels U x, (T:ℝ)^2 := by
      apply sum_le_sum
      intro i hi'
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j ∈ hitLabels U y \ neighbors U i,(1:ℝ) := by
          apply sum_le_sum
          intro j hj
          rw [abs_mul]
          simpa using mul_le_mul (hsign i) (hsign j) (abs_nonneg _) zero_le_one
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul,mul_one]
          exact_mod_cast (card_le_card sdiff_subset).trans (hitLabels_card hy hT)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have ht : ((hitLabels U x).card:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast hitLabels_card hx hT
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq (by ring)

theorem shifts_card {n lo hi p q H : ℕ} {x : Point} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hx : x ∈ box n p q 1 1 lo hi lo hi) :
    (shifts n lo hi p q H x).card ≤ 2*H+1 := by
  let Y := shifts n lo hi p q H x
  let k := fun y : Point => (y.1-x.1)/(q:ℤ)
  have hr (y : Point) (hy : y ∈ Y) :
      y.1-x.1 = (q:ℤ)*k y ∧ x.2-y.2 = (p:ℤ)*k y := by
    have h1 : 1 ∈ Icc 1 1 := by simp
    obtain ⟨t,ht,hs,_⟩ := B33SquareShift.common_shift hp hq hpq hp.one_lt hq.one_lt h1 h1 h1 h1 hx (mem_filter.mp hy).1
    have hq₀ : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have hk : k y = t := by dsimp [k]; rw [ht,Int.mul_ediv_cancel_left _ hq₀]
    simpa only [hk] using And.intro ht hs
  have him : Y.image k ⊆ Icc (-(H:ℤ)) (H:ℤ) := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp hy).2)
  have hinj : Set.InjOn k (Y : Set Point) := by
    intro y hy z hz he
    obtain ⟨hy₁,hy₂⟩ := hr y hy
    obtain ⟨hz₁,hz₂⟩ := hr z hz
    rw [he] at hy₁ hy₂
    exact Prod.ext (by linarith) (by linarith)
  change Y.card ≤ _
  rw [← card_image_of_injOn hinj]
  apply (card_le_card him).trans
  rw [Int.card_Icc]
  omega

theorem nearby_bound (n lo hi p q U H T : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hT : ∀ k : ℕ, 0 < k → k ≤ hi → k.divisors.card ≤ T) :
    |nearby n lo hi U p q H| ≤
      ((box n p q 1 1 lo hi lo hi).card:ℝ)*(2*H+1)*(T:ℝ)^4 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _x ∈ box n p q 1 1 lo hi lo hi,(2*(H:ℝ)+1)*(T:ℝ)^4 := by
      apply sum_le_sum
      intro x hx
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _y ∈ shifts n lo hi p q H x,(T:ℝ)^4 :=
          sum_le_sum (fun _ hy => hitWeight_bound hx (mem_filter.mp hy).1 hT)
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast shifts_card hp hq hpq hx
    _ = _ := by simp [mul_assoc]

def indicator (i : Pair) (x : Point) : ℝ :=
  if (i.1:ℤ) ∣ x.1 ∧ (i.2:ℤ) ∣ x.2 then sign i else 0

theorem count_indicator (n lo hi p q : ℕ) (i : Pair) :
    sign i * ((box n p q i.1 i.2 lo hi lo hi).card:ℝ) =
      ∑ x ∈ box n p q 1 1 lo hi lo hi, indicator i x := by
  have hbox : box n p q i.1 i.2 lo hi lo hi = (box n p q 1 1 lo hi lo hi).filter
      (fun x => (i.1:ℤ) ∣ x.1 ∧ (i.2:ℤ) ∣ x.2) := by
    ext x; simp [B33BoxCount.box,and_assoc]
  unfold indicator
  rw [hbox,← sum_filter]
  simp [mul_comm]

theorem hitWeight_eq (U : ℕ) (x y : Point) :
    hitWeight U x y = ∑ i ∈ distinctGrid U, ∑ j ∈ distinctGrid U \ neighbors U i,
      indicator i x * indicator j y := by
  unfold hitWeight hitLabels
  rw [sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases h : (i.1:ℤ) ∣ x.1 ∧ (i.2:ℤ) ∣ x.2
  · rw [if_pos h,show indicator i x = sign i from if_pos h]
    have hs : ((distinctGrid U).filter (fun j => (j.1:ℤ) ∣ y.1 ∧ (j.2:ℤ) ∣ y.2)) \ neighbors U i =
        (distinctGrid U \ neighbors U i).filter (fun j => (j.1:ℤ) ∣ y.1 ∧ (j.2:ℤ) ∣ y.2) := by
      ext j; simp only [mem_sdiff,mem_filter]; tauto
    rw [hs,sum_filter]
    apply sum_congr rfl
    intro j hj
    by_cases hj' : (j.1:ℤ) ∣ y.1 ∧ (j.2:ℤ) ∣ y.2 <;> simp [indicator,hj']
  · simp [indicator,h]

def far (n lo hi U p q H : ℕ) : ℝ :=
  let S := box n p q 1 1 lo hi lo hi
  ∑ x ∈ S, ∑ y ∈ S \ shifts n lo hi p q H x, hitWeight U x y

theorem count_off_split (n lo hi U p q H : ℕ) :
    off U (fun i => sign i * ((box n p q i.1 i.2 lo hi lo hi).card:ℝ)) =
    nearby n lo hi U p q H + far n lo hi U p q H := by
  let S := box n p q 1 1 lo hi lo hi
  let D := distinctGrid U
  let J := fun i => D \ neighbors U i
  let f := fun i j x y => indicator i x * indicator j y
  calc
    _ = ∑ i ∈ D, ∑ j ∈ J i, ∑ x ∈ S, ∑ y ∈ S, f i j x y := by
      unfold off
      simp_rw [count_indicator, sum_mul_sum]
      rfl
    _ = ∑ i ∈ D, ∑ x ∈ S, ∑ j ∈ J i, ∑ y ∈ S, f i j x y := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ x ∈ S, ∑ i ∈ D, ∑ j ∈ J i, ∑ y ∈ S, f i j x y := sum_comm
    _ = ∑ x ∈ S, ∑ i ∈ D, ∑ y ∈ S, ∑ j ∈ J i, f i j x y :=
      sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_comm))
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ i ∈ D, ∑ j ∈ J i, f i j x y := sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ x ∈ S, ∑ y ∈ S, hitWeight U x y := by
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => (hitWeight_eq U x y).symm))
    _ = _ := by
      unfold nearby far
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x hx
      rw [add_comm]
      exact (sum_sdiff (filter_subset _ _) (f := fun y => hitWeight U x y)).symm

end
end B33OffShortShift

end

section

namespace B33WholeRowCenter
open Finset Filter ArithmeticFunction B33SignedSquare B33RHKernelMain
open B33IntervalMain B33BoxRows B33BalancedSquare B33PrimeRowKernel B33Kernel
noncomputable section

def admissible (n : ℕ) (j : Pair) : Prop :=
  j.1.Prime ∧ j.2.Prime ∧ j.1 ≠ j.2 ∧ U n < j.1 ∧ U n < j.2 ∧ j.1 ≤ n ∧ j.2 ≤ n

def centered (n lo hi : ℕ) (S : Finset Pair) :=
  ∑ j ∈ S, primeWeight j * ∑ i ∈ grid (U n), term n lo hi j i

def raw (n lo hi : ℕ) (S : Finset Pair) :=
  ∑ j ∈ S, primeWeight j * row n lo hi (U n) j.1 j.2

theorem full_row_difference (n lo hi : ℕ) (S : Finset Pair)
    (hS : ∀ j ∈ S, admissible n j) :
    raw n lo hi S - centered n lo hi S =
      (∑ j ∈ S,primeWeight j * densityLength n lo hi j.1 j.2) * quadratic muWeight (U n) n := by
  unfold raw centered
  rw [← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  rintro ⟨p,q⟩ hj
  obtain ⟨hp,hq,hpq,hpU,hqU,_,_⟩ := hS _ hj
  rw [sum_term_eq _ _ _ _ _ _ hp.pos,rowKernel_eq hp hq hpq hpU hqU]
  ring

theorem geometry_bound {n : ℕ} (hn : 1 ≤ n) (lo hi : ℕ) (S : Finset Pair)
    (hS : ∀ j ∈ S, admissible n j) :
    0 ≤ (∑ j ∈ S,primeWeight j * densityLength n lo hi j.1 j.2) ∧
    (∑ j ∈ S,primeWeight j * densityLength n lo hi j.1 j.2) ≤ n*(L n)^4 := by
  let I := Icc 1 n
  have hsub : S ⊆ I.product I := by
    intro j hj
    have h := hS j hj
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.1.pos,h.2.2.2.2.2.1⟩,
      mem_Icc.mpr ⟨h.2.1.pos,h.2.2.2.2.2.2⟩⟩
  have hpos (j : Pair) : 0 ≤ primeWeight j := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  refine ⟨sum_nonneg fun j hj => mul_nonneg (hpos _) (densityLength_bounds _ _ _ _ _ (hS _ hj).1.pos (hS _ hj).2.1.pos).1,?_⟩
  let H := fun j : Pair => (n:ℝ)/((j.1:ℝ)*j.2)
  calc
    _ ≤ ∑ j ∈ S,primeWeight j*H j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (densityLength_bounds _ _ _ _ _ (hS _ hj).1.pos (hS _ hj).2.1.pos).2 (hpos _)
    _ ≤ ∑ j ∈ I.product I,primeWeight j*H j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => mul_nonneg (hpos _) (by dsimp [H]; positivity))
    _ = B33WeightedMain.weight I I (fun p q => (n:ℝ)/((p:ℝ)*q)) := sum_product _ _ _
    _ ≤ _ := (B33WeightedMain.weight_bounds hn I I (by rfl) (by rfl) _
      (fun _ _ _ _ => ⟨by positivity,le_rfl⟩)).2

theorem full_row_log_rates (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ lo hi : ℕ, ∀ S : Finset Pair,
      (∀ j ∈ S, admissible n j) →
      |raw n lo hi S - centered n lo hi S| ≤ (n:ℝ)/(L n)^A := by
  filter_upwards [kernel_all_log_rates hRH (A+4),eventually_ge_atTop 1] with n hk hn
  intro lo hi S hS
  have hL : 0 < L n := by
    unfold L
    linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)]
  rw [full_row_difference n lo hi S hS,abs_mul,abs_of_nonneg (geometry_bound hn lo hi S hS).1]
  apply (mul_le_mul (geometry_bound hn lo hi S hS).2 hk (abs_nonneg _) (by positivity)).trans_eq
  rw [pow_add]
  field_simp

end
end B33WholeRowCenter

end

section

namespace B33TrueShift
open Finset ArithmeticFunction B33SignedSquare B33BoxCount B33OffShortShift
open scoped Classical
noncomputable section

def trunc (U : ℕ) (a : ℤ) : ℝ :=
  ∑ d ∈ Ioc 0 U, if (d:ℤ) ∣ a then (moebius d:ℝ) else 0
def point (U : ℕ) (x : Point) : ℝ := trunc U x.1 * trunc U x.2
def points (n lo hi : ℕ) (j : Pair) := box n j.1 j.2 1 1 lo hi lo hi

theorem row_points (n lo hi U : ℕ) (j : Pair) :
    B33BoxRows.row n lo hi U j.1 j.2 = ∑ x ∈ points n lo hi j, point U x := by
  have hI : Icc 1 U = Ioc 0 U := by ext x; simp only [mem_Icc,mem_Ioc]; omega
  unfold B33BoxRows.row
  rw [hI]
  calc
    _ = ∑ i ∈ grid U, sign i*((box n j.1 j.2 i.1 i.2 lo hi lo hi).card:ℝ) :=
      (sum_product _ _ (fun i => sign i*((box n j.1 j.2 i.1 i.2 lo hi lo hi).card:ℝ))).symm
    _ = ∑ x ∈ points n lo hi j,∑ i ∈ grid U, indicator i x := by
      simp_rw [count_indicator]
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      rw [show (∑ i ∈ grid U, indicator i x) =
        ∑ d ∈ Ioc 0 U, ∑ e ∈ Ioc 0 U, indicator (d,e) x from sum_product _ _ _,point,trunc,trunc,sum_mul_sum]
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e he
      by_cases h₁ : (d:ℤ) ∣ x.1 <;> by_cases h₂ : (e:ℤ) ∣ x.2 <;> simp [indicator,sign,h₁,h₂]

def close (q H : ℕ) (x y : Point) : Prop := |y.1-x.1| ≤ (q:ℤ)*H
theorem close_comm (q H : ℕ) (x y : Point) : close q H x y ↔ close q H y x := by
  unfold close; rw [abs_sub_comm]

private theorem close_subset (n lo hi p q H : ℕ) (hq : 0 < q) (x : Point) :
    (points n lo hi (p,q)).filter (close q H x) ⊆ shifts n lo hi p q H x := by
  intro y hy
  obtain ⟨hm,h⟩ := mem_filter.mp hy
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold shifts
  refine mem_filter.mpr ⟨hm,abs_le.mpr ⟨?_,?_⟩⟩
  · apply (Int.le_ediv_iff_mul_le hq').mpr
    linarith only [hl]
  · have hh : (y.1-x.1)/(q:ℤ) < (H:ℤ)+1 := by
      apply (Int.ediv_lt_iff_lt_mul hq').mpr
      nlinarith only [hu,hq']
    omega

def nearSum (n lo hi U H : ℕ) (j : Pair) : ℝ :=
  let V := points n lo hi j
  ∑ x ∈ V, ∑ y ∈ V.filter (close j.2 H x), point U x*point U y
def farSum (n lo hi U H : ℕ) (j : Pair) : ℝ :=
  let V := points n lo hi j
  ∑ x ∈ V, ∑ y ∈ V.filter (fun y => ¬ close j.2 H x y), point U x*point U y

theorem split (n lo hi U H : ℕ) (j : Pair) :
    (B33BoxRows.row n lo hi U j.1 j.2)^2 = nearSum n lo hi U H j + farSum n lo hi U H j := by
  rw [row_points,sq,sum_mul_sum]
  unfold nearSum farSum
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun x _ => (sum_filter_add_sum_filter_not _ _ _).symm)

theorem near_energy (n lo hi U p q H : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    |nearSum n lo hi U H (p,q)| ≤
      (2*(H:ℝ)+1) * ∑ x ∈ points n lo hi (p,q), (point U x)^2 := by
  let V := points n lo hi (p,q)
  let E := fun x => V.filter (close q H x)
  let f := point U
  have hcard (x : Point) (hx : x ∈ V) : (E x).card ≤ 2*H+1 :=
    (card_le_card (close_subset n lo hi p q H hq.pos x)).trans (shifts_card hp hq hpq hx)
  have swap : (∑ x ∈ V, ∑ y ∈ E x,(f y)^2) = ∑ x ∈ V, ∑ _y ∈ E x,(f x)^2 := by
    simp only [E,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    exact sum_congr rfl (fun y _ => by rw [close_comm q H y x])
  have hbound : (∑ x ∈ V,∑ _y ∈ E x,(f x)^2) ≤ (2*(H:ℝ)+1)* ∑ x ∈ V,(f x)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard x hx) (sq_nonneg _)
  change |∑ x ∈ V,∑ y ∈ E x,f x*f y| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  have habs : (∑ x ∈ V,|∑ y ∈ E x,f x*f y|) ≤
      ∑ x ∈ V,∑ y ∈ E x,((f x)^2+(f y)^2)/2 := by
    apply sum_le_sum
    intro x hx
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro y hy
    rw [abs_mul]
    nlinarith only [sq_nonneg (|f x|-|f y|),sq_abs (f x),sq_abs (f y)]
  apply habs.trans
  simp_rw [← sum_div,sum_add_distrib]
  rw [swap]
  change _ ≤ (2*(H:ℝ)+1)*∑ x ∈ V,(f x)^2
  linarith

end
end B33TrueShift

end

section

namespace B33ShiftEnergy
open Finset ArithmeticFunction B33SignedSquare B33OffShortShift B33TrueShift
open scoped Classical
noncomputable section

def tau (m : ℕ) : ℝ := m.divisors.card
def cost (n m : ℕ) := (tau m)^2 * (tau (n-m))^2
def rowsAt (n m : ℕ) (j : Pair) : Prop := j.1 ∣ m ∧ j.2 ∣ n-m

theorem trunc_bound {U a m : ℕ} (ham : a ∣ m) (hm : 0 < m) :
    |trunc U (a:ℤ)| ≤ tau m := by
  let D := (Ioc 0 U).filter (fun d : ℕ => (d:ℤ) ∣ (a:ℤ))
  have hsub : D ⊆ m.divisors := by
    intro d hd
    have hda : d ∣ a := by exact_mod_cast (mem_filter.mp hd).2
    exact Nat.mem_divisors.mpr ⟨hda.trans ham,hm.ne'⟩
  unfold trunc
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ D,(1:ℝ) := sum_le_sum fun d _ => B33Kernel.moebius_abs_le d
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one,tau]; exact_mod_cast card_le_card hsub

private theorem coords {n lo hi p q : ℕ} {x : Point} (hx : x ∈ points n lo hi (p,q)) :
    0 < x.1 ∧ 0 < x.2 ∧ p*x.1.toNat+q*x.2.toNat=n := by
  obtain ⟨hxy,hl,_⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hxy
  have ha' := lt_of_le_of_lt (Int.natCast_nonneg lo) (mem_Ioc.mp ha).1
  have hb' := lt_of_le_of_lt (Int.natCast_nonneg lo) (mem_Ioc.mp hb).1
  refine ⟨ha',hb',?_⟩
  change (p:ℤ)*x.1 + (q:ℤ)*x.2 = (n:ℤ) at hl
  exact_mod_cast (show (p:ℤ)*(x.1.toNat:ℤ)+(q:ℤ)*(x.2.toNat:ℤ)=(n:ℤ) by
    simpa only [Int.toNat_of_nonneg ha'.le,Int.toNat_of_nonneg hb'.le] using hl)

theorem row_energy (n lo hi U p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    (∑ x ∈ points n lo hi (p,q),(point U x)^2) ≤
      ∑ m ∈ (Ioo 0 n).filter (fun m => rowsAt n m (p,q)),cost n m := by
  let V := points n lo hi (p,q)
  let f := fun x : Point => p*x.1.toNat
  have info (x : Point) (hx : x ∈ V) :
      0 < f x ∧ f x < n ∧ n-f x = q*x.2.toNat ∧ rowsAt n (f x) (p,q) := by
    obtain ⟨ha,hb,hl⟩ := coords hx
    have haN : 0 < x.1.toNat := by omega
    have hbN : 0 < x.2.toNat := by omega
    have h1 := Nat.mul_pos hp haN
    have h2 := Nat.mul_pos hq hbN
    dsimp [f]
    have hn : n-p*x.1.toNat=q*x.2.toNat := by omega
    exact ⟨h1,by omega,hn, Nat.dvd_mul_right _ _, hn ▸ Nat.dvd_mul_right _ _⟩
  have hinj : Set.InjOn f (V : Set Point) := by
    intro x hx y hy hxy
    obtain ⟨hxa,hxb,hxL⟩ := coords hx
    obtain ⟨hya,hyb,hyL⟩ := coords hy
    have h1 : x.1.toNat=y.1.toNat := Nat.eq_of_mul_eq_mul_left hp hxy
    rw [h1] at hxL
    have h2 : x.2.toNat=y.2.toNat := Nat.eq_of_mul_eq_mul_left hq (by omega)
    exact Prod.ext (by omega) (by omega)
  have him : V.image f ⊆ (Ioo 0 n).filter (fun m => rowsAt n m (p,q)) := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2,_,h3⟩ := info x hx
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨h1,h2⟩,h3⟩
  calc
    _ ≤ ∑ x ∈ V,cost n (f x) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨ha,hb,_⟩ := coords hx
      obtain ⟨hm,hlt,hother,_⟩ := info x hx
      have h1 := trunc_bound (U:=U) (Nat.dvd_mul_left x.1.toNat p) hm
      have h2 := trunc_bound (U:=U) (m:=n-f x)
        (show x.2.toNat ∣ n-f x by rw [hother]; exact Nat.dvd_mul_left _ _) (by omega)
      rw [Int.toNat_of_nonneg ha.le] at h1
      rw [Int.toNat_of_nonneg hb.le] at h2
      unfold point cost
      rw [mul_pow]
      exact mul_le_mul (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2)
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _)
    _ = ∑ m ∈ V.image f,cost n m := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg him (fun m _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))

end
end B33ShiftEnergy

end

section

namespace B33UnbalancedTrunc
open Finset B33TrueShift B33UnbalancedRectangle
open scoped Classical
noncomputable section

private theorem card_divisors_mul_le (g a : ℕ) :
    (g*a).divisors.card ≤ g.divisors.card*a.divisors.card := by
  let S := g.divisors.product a.divisors
  let f := fun ij : ℕ × ℕ => ij.1*ij.2
  have hsub : (g*a).divisors ⊆ S.image f := by
    intro k hk
    obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hk
    have hg : g ≠ 0 := fun h => h0 (by simp [h])
    have ha : a ≠ 0 := fun h => h0 (by simp [h])
    obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,hg⟩,Nat.mem_divisors.mpr ⟨hv,ha⟩⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (Finset.card_product _ _).le)

def factorWeight (U g a : ℕ) : ℂ := (trunc U ((g*a:ℕ):ℤ):ℂ)

theorem moment {U g T : ℕ} (hg : 0 < g) (A : Finset ℕ) (hA : A ⊆ Ioc 0 T) :
    ∑ a ∈ A,‖factorWeight U g a‖^2 ≤ (g.divisors.card:ℝ)^2*((T:ℝ)*(harmonic T:ℝ)^3) := by
  calc
    _ ≤ ∑ a ∈ A,(g.divisors.card:ℝ)^2*(a.divisors.card:ℝ)^2 := by
      apply sum_le_sum
      intro a ha
      have hp := Nat.mul_pos hg (mem_Ioc.mp (hA ha)).1
      have h := B33ShiftEnergy.trunc_bound (U:=U) (show g*a ∣ g*a from dvd_rfl) hp
      have h' : ‖factorWeight U g a‖ ≤ (g.divisors.card:ℝ)*(a.divisors.card:ℝ) := by
        unfold factorWeight
        rw [Complex.norm_real,Real.norm_eq_abs]
        apply h.trans
        unfold B33ShiftEnergy.tau
        exact_mod_cast card_divisors_mul_le g a
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h' 2
    _ ≤ ∑ a ∈ Ioc 0 T,(g.divisors.card:ℝ)^2*(a.divisors.card:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (B33DivisorMoment.sum_divisor_second_power_le T) (sq_nonneg _)

theorem rectangle {c : ℕ} [NeZero c] {U g T : ℕ} (hg : 0 < g) (A P : Finset ℕ)
    (hA : A ⊆ Ioc 0 T) (y : ℕ → ℂ) (r : ZMod c) (hr : IsUnit r)
    (ha : ∀ a ∈ A,IsUnit (a:ZMod c)) (E : ℝ) (hE : 0 ≤ E)
    (hP : ∀ χ : DirichletCharacter ℂ c, χ ≠ 1 → ‖∑ p ∈ P,y p*χ (p:ZMod c)‖ ≤ E) :
    ‖(∑ a ∈ A,∑ p ∈ P,if (a:ZMod c)*(p:ZMod c)=r then factorWeight U g a*y p else 0) -
      (∑ a ∈ A,factorWeight U g a)*(∑ p ∈ P,y p*(1:DirichletCharacter ℂ c) (p:ZMod c))/(c.totient:ℂ)‖ ≤
      E*Real.sqrt (((1+T/c:ℕ):ℝ)*((g.divisors.card:ℝ)^2*((T:ℝ)*(harmonic T:ℝ)^3))) := by
  have h := energy_bound A P hA (factorWeight U g) y r hr ha E hE hP
  rw [Nat.sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (moment hg A hA) (by positivity))) hE)

end
end B33UnbalancedTrunc

end

section

namespace B33ShortFactorSplit
open Finset ArithmeticFunction
open scoped Classical
noncomputable section

theorem trunc_mul {g u : ℕ} (hg : 0 < g) (hu : 0 < u) (U : ℕ) :
    B33TrueShift.trunc U ((g*u:ℕ):ℤ) =
      ∑ b ∈ g.divisors, (moebius b:ℝ) *
        ∑ d ∈ u.divisors, if d.Coprime g ∧ b*d ≤ U then (moebius d:ℝ) else 0 := by
  let left := (Ioc 0 U).filter (fun d => d ∣ g*u ∧ Squarefree d)
  let right := (g.divisors.product u.divisors).filter
    (fun bd => bd.2.Coprime g ∧ bd.1*bd.2 ≤ U ∧ Squarefree (bd.1*bd.2))
  have hleft : B33TrueShift.trunc U ((g*u:ℕ):ℤ) = ∑ d ∈ left, (moebius d:ℝ) := by
    rw [B33TrueShift.trunc,show left=(Ioc 0 U).filter _ from rfl,sum_filter]
    apply sum_congr rfl
    intro d _
    simp only [Int.natCast_dvd_natCast]
    by_cases hs : Squarefree d
    · simp [hs]
    · simp [hs,moebius_eq_zero_of_not_squarefree hs]
  have bridge : (∑ bd ∈ right, (moebius (bd.1*bd.2):ℝ)) =
      ∑ d ∈ left, (moebius d:ℝ) := by
    apply sum_bij (fun bd _ => bd.1*bd.2)
    · intro bd h
      obtain ⟨hm,_,hU,hs⟩ := mem_filter.mp h
      obtain ⟨hb,hd⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨Nat.mul_pos (Nat.pos_of_mem_divisors hb) (Nat.pos_of_mem_divisors hd),hU⟩,
        Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hb) (Nat.dvd_of_mem_divisors hd),hs⟩
    · intro bd hb cd hc he
      have hparts (p : ℕ × ℕ) (hp : p ∈ right) : (p.1*p.2).gcd g = p.1 := by
        obtain ⟨hm,hcop,_,_⟩ := mem_filter.mp hp
        rw [mul_comm]
        exact Nat.gcd_mul_of_coprime_of_dvd hcop
          (Nat.dvd_of_mem_divisors (mem_product.mp hm).1)
      have hfst : bd.1=cd.1 := by rw [← hparts bd hb,← hparts cd hc,he]
      have hpos := Nat.pos_of_mem_divisors (mem_product.mp (mem_filter.mp hb).1).1
      exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hpos (by simpa only [← hfst] using he))
    · intro d hd
      obtain ⟨hU,hdiv,hs⟩ := mem_filter.mp hd
      let b := d.gcd g
      let a := d/b
      have hb : b ∣ g := Nat.gcd_dvd_right d g
      have hba : b*a=d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d g)
      have hac : a.Coprime g := Nat.coprime_div_gcd_of_squarefree hs
      have hav : a ∣ u := hac.dvd_of_dvd_mul_left
        ((show a ∣ d from ⟨b,by rw [mul_comm,hba]⟩).trans hdiv)
      refine ⟨(b,a),mem_filter.mpr ⟨mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hb,hg.ne'⟩,Nat.mem_divisors.mpr ⟨hav,hu.ne'⟩⟩,
        hac,?_,?_⟩,hba⟩
      · change b*a ≤ U
        rw [hba]
        exact (mem_Ioc.mp hU).2
      · change Squarefree (b*a)
        rwa [hba]
    · intro _ _
      rfl
  rw [hleft,← bridge,show right=(g.divisors.product u.divisors).filter _ from rfl,sum_filter]
  let term : ℕ × ℕ → ℝ := fun bd =>
      if bd.2.Coprime g ∧ bd.1*bd.2 ≤ U ∧ Squarefree (bd.1*bd.2)
      then (moebius (bd.1*bd.2):ℝ) else 0
  trans (∑ bd ∈ g.divisors.product u.divisors, term bd)
  · apply sum_congr rfl
    intro bd _
    by_cases h : bd.2.Coprime g ∧ bd.1*bd.2 ≤ U ∧ Squarefree (bd.1*bd.2) <;> simp [term,h]
  refine (sum_product g.divisors u.divisors term).trans ?_
  apply sum_congr rfl
  intro b hb
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  dsimp only [term]
  by_cases h : d.Coprime g ∧ b*d ≤ U
  · have hcop : b.Coprime d := (h.1.coprime_dvd_right (Nat.dvd_of_mem_divisors hb)).symm
    by_cases hs : Squarefree (b*d)
    · rw [ite_eq_left h,ite_eq_left ⟨h.1,h.2,hs⟩,
        isMultiplicative_moebius.map_mul_of_coprime hcop,Int.cast_mul]
    · rw [ite_eq_left h,ite_eq_right (fun he => hs he.2.2)]
      exact_mod_cast (show (0:ℤ)=moebius b*moebius d by
        rw [← isMultiplicative_moebius.map_mul_of_coprime hcop,moebius_eq_zero_of_not_squarefree hs])
  · rw [ite_eq_right h,ite_eq_right (fun he => h ⟨he.1,he.2.1⟩),mul_zero]

end
end B33ShortFactorSplit

end

section

namespace B33PrincipalCofactor
open Finset Filter B33Kernel B33RHKernelMain ArithmeticFunction
open scoped Topology
noncomputable section

theorem uniform_reduced (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e ∈ Icc 1 (U n), ∀ d ∈ Icc 1 (R n),
      |cofactorMean e (U n/d)| ≤ 1/(L n)^A := by
  obtain ⟨N₀,hN₀⟩ := B33Input.T33.mob_small hRH A
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have he4 : ∀ᶠ x : ℝ in atTop,4 ≤ x^(1/32:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).eventually_ge_atTop 4
  have he9 : ∀ᶠ x : ℝ in atTop,4 ≤ x^(9/800:ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<9/800)).eventually_ge_atTop 4
  filter_upwards [cast.eventually he4,cast.eventually he9,eventually_ge_atTop (max N₀ 1)] with n hx h9 hn
  intro e he d hd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n from (le_max_right _ _).trans hn)
  have hn₀ : (0:ℝ) < n := by linarith
  have hp : n ≤ n^2 := le_self_pow₀ (by exact_mod_cast hn') (by decide)
  have hU : (U n:ℝ) ≤ (n:ℝ)^(1/16:ℝ) := Nat.floor_le (by positivity)
  have hR : (R n:ℝ) ≤ (n:ℝ)^(1/32:ℝ) := Nat.floor_le (by positivity)
  have hmod : (e:ℝ) ≤ ((n^2:ℕ):ℝ)^(1/20:ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul hn₀.le]
    exact (by exact_mod_cast (mem_Icc.mp he).2 : (e:ℝ) ≤ U n).trans
      (hU.trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)))
  have hmin : ((n^2:ℕ):ℝ)^(1/100:ℝ) ≤ (U n/d:ℕ) := by
    push_cast
    rw [← Real.rpow_natCast_mul hn₀.le]
    have hF := B33ScaleFacts.floor_sq_div_ge_quarter hx (mem_Icc.mp hd).1
      ((by exact_mod_cast (mem_Icc.mp hd).2 : (d:ℝ) ≤ R n).trans hR)
    rw [B33ScaleFacts.power_sq] at hF
    have hs : (n:ℝ)^(1/32:ℝ)=(n:ℝ)^(1/50:ℝ)*(n:ℝ)^(9/800:ℝ) := by
      rw [← Real.rpow_add hn₀]; norm_num
    have hm := mul_le_mul_of_nonneg_left h9 (show 0 ≤ (n:ℝ)^(1/50:ℝ) by positivity)
    rw [← hs] at hm
    unfold U
    norm_num
    linarith only [hm,hF]
  have hmax : U n/d ≤ n^2 := (Nat.div_le_self _ _).trans
    ((Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn' (by norm_num))).trans hp)
  have hh := hN₀ (n^2) ((le_max_left _ _).trans (hn.trans hp)) e (mem_Icc.mp he).1 hmod _ hmin hmax
  have hl : L n ≤ 1+Real.log ((n^2:ℕ):ℝ) := by
    unfold L
    refine add_le_add le_rfl (Real.log_le_log hn₀ (by exact_mod_cast hp))
  have hl₀ : 0 < L n := by unfold L; linarith [Real.log_nonneg hn']
  exact hh.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl₀.le hl A))

def coefficient (g e u : ℕ) : ℝ :=
  ∑ d ∈ g.divisors,(moebius d:ℝ)*cofactorMean e (u/d)

theorem coefficient_bound (hRH : RiemannHypothesis) (A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ e ∈ Icc 1 (U n), ∀ g ≤ R n,
      |coefficient g e (U n)| ≤ (g.divisors.card:ℝ)/(L n)^A := by
  filter_upwards [uniform_reduced hRH A] with n h
  intro e he g hg
  unfold coefficient
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ g.divisors,1/(L n)^A := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      have hh : d ∈ Icc 1 (R n) := mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hg⟩
      simpa only [one_mul] using mul_le_mul (moebius_abs_le d) (h e he d hh) (abs_nonneg _) zero_le_one
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one_div]

end
end B33PrincipalCofactor

end

section

namespace B33PrincipalInterval

open Finset ArithmeticFunction B33TrueShift B33CoprimeProgressionCount
open scoped Classical
noncomputable section

def shortTags (U b g : ℕ) : Finset ℕ :=
  (Icc 1 (U/b)).filter (fun d => d.Coprime g)

private theorem trunc_expansion {g U : ℕ} {u : ℤ} (hg : 0 < g) (hu : 0 < u) :
    trunc U ((g:ℤ)*u) =
      ∑ b ∈ g.divisors,(moebius b:ℝ)*∑ d ∈ shortTags U b g,
        if (d:ℤ) ∣ u then (moebius d:ℝ) else 0 := by
  have huN : 0 < u.natAbs := Int.natAbs_pos.mpr hu.ne'
  have huZ : (u.natAbs:ℤ)=u := by rw [Int.natCast_natAbs,abs_of_pos hu]
  rw [←huZ,←Nat.cast_mul,B33ShortFactorSplit.trunc_mul hg huN]
  apply sum_congr rfl
  intro b hb
  congr 1
  rw [←sum_filter,←sum_filter]
  congr 1
  ext d
  have hb₀ := Nat.pos_of_mem_divisors hb
  have hbound : b*d ≤ U ↔ d ≤ U/b := by
    rw [Nat.le_div_iff_mul_le hb₀,Nat.mul_comm b d]
  simp only [shortTags,mem_filter,Nat.mem_divisors,mem_Icc,Int.natCast_dvd_natCast,hbound]
  constructor
  · rintro ⟨⟨hd,_⟩,hcop,hU⟩
    exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd huN,hU⟩,hcop⟩,hd⟩
  · rintro ⟨⟨⟨_,hU⟩,hcop⟩,hd⟩
    exact ⟨⟨hd,huN.ne'⟩,hcop,hU⟩

def intervalSum (l h : ℤ) (g c U : ℕ) : ℝ :=
  ∑ u ∈ (Ioc l h).filter (fun u => u.natAbs.Coprime c),trunc U ((g:ℤ)*u)

theorem interval_expansion {l h : ℤ} {g c U : ℕ} (hl : 0 ≤ l) (hg : 0 < g) :
    intervalSum l h g c U =
      ∑ b ∈ g.divisors,(moebius b:ℝ)*∑ d ∈ shortTags U b g,(moebius d:ℝ)*(count l h d c:ℝ) := by
  let I := (Ioc l h).filter (fun u => u.natAbs.Coprime c)
  unfold intervalSum
  change (∑ u ∈ I,trunc U ((g:ℤ)*u)) = _
  calc
    _ = ∑ u ∈ I,∑ b ∈ g.divisors,(moebius b:ℝ)*∑ d ∈ shortTags U b g,
        if (d:ℤ) ∣ u then (moebius d:ℝ) else 0 := by
      exact sum_congr rfl (fun u hu => trunc_expansion hg
        (hl.trans_lt (mem_Ioc.mp (mem_filter.mp hu).1).1))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [←mul_sum,sum_comm]
      congr 1
      apply sum_congr rfl
      intro d _
      rw [←sum_filter]
      have he : I.filter (fun u => (d:ℤ) ∣ u) =
          (Ioc l h).filter (fun u => (d:ℤ) ∣ u ∧ u.natAbs.Coprime c) := by
        ext u
        simp [I,and_comm,and_left_comm]
      rw [he]
      simp [count,mul_comm]

theorem count_eq_zero_of_nonunit {l h : ℤ} {d c : ℕ} (hn : ¬d.Coprime c) :
    count l h d c = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro u hu ⟨hd,hcop⟩
  exact hn (hcop.coprime_dvd_left (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd))

private theorem coprime_tags {g c e q d U : ℕ} (hq : q.Prime) (hU : U < q)
    (hprod : g*c=q*e) (hd : 0 < d) (hdU : d ≤ U) :
    (d.Coprime g ∧ d.Coprime c) ↔ d.Coprime e := by
  have hdq : d.Coprime q := (hq.coprime_iff_not_dvd.2
    (fun he => (not_le_of_gt (hdU.trans_lt hU)) (Nat.le_of_dvd hd he))).symm
  rw [←Nat.coprime_mul_iff_right,hprod,Nat.coprime_mul_iff_right,and_iff_right hdq]

private def density (l h : ℤ) (d c : ℕ) : ℝ :=
  if d.Coprime c then span l h*(c.totient:ℝ)/((d:ℝ)*c) else 0

private theorem density_error (l h : ℤ) {d c : ℕ} (hd : 0 < d) (hc : 0 < c) :
    |(count l h d c:ℝ)-density l h d c| ≤ c.divisors.card := by
  unfold density
  by_cases hh : d.Coprime c
  · simpa only [ite_eq_left hh] using count_error l h hd hc hh
  · simp [hh,count_eq_zero_of_nonunit hh]

private theorem density_sum {l h : ℤ} {g c e q U : ℕ}
    (hq : q.Prime) (hU : U < q) (hprod : g*c=q*e) :
    (∑ b ∈ g.divisors,(moebius b:ℝ)*∑ d ∈ shortTags U b g,
      (moebius d:ℝ)*density l h d c) =
      (span l h*(c.totient:ℝ)/(c:ℝ))*B33PrincipalCofactor.coefficient g e U := by
  let A := span l h*(c.totient:ℝ)/(c:ℝ)
  have he (b : ℕ) (hb : b ∈ g.divisors) :
      (∑ d ∈ shortTags U b g,(moebius d:ℝ)*density l h d c) =
        A*B33Kernel.cofactorMean e (U/b) := by
    unfold B33Kernel.cofactorMean B33Kernel.muWeight shortTags
    simp only [sum_filter,mul_sum]
    apply sum_congr rfl
    intro d hd
    have hd₀ := (mem_Icc.mp hd).1
    have hdU := (mem_Icc.mp hd).2.trans (Nat.div_le_self _ _)
    have hcop := coprime_tags hq hU hprod hd₀ hdU
    by_cases h₁ : d.Coprime g <;> by_cases h₂ : d.Coprime c
    · have h := hcop.1 ⟨h₁,h₂⟩
      rw [ite_eq_left h₁,density,ite_eq_left h₂,ite_eq_left h]
      dsimp only [A]
      ring
    · have h : ¬d.Coprime e := fun h => h₂ (hcop.2 h).2
      rw [ite_eq_left h₁,density,ite_eq_right h₂,ite_eq_right h,mul_zero,mul_zero]
    · have h : ¬d.Coprime e := fun h => h₁ (hcop.2 h).1
      rw [ite_eq_right h₁,ite_eq_right h,mul_zero]
    · have h : ¬d.Coprime e := fun h => h₁ (hcop.2 h).1
      rw [ite_eq_right h₁,ite_eq_right h,mul_zero]
  unfold B33PrincipalCofactor.coefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [he b hb]
  ring

set_option maxHeartbeats 900000 in
theorem principal_interval_error {l h : ℤ} {g c e q U : ℕ} (hl : 0 ≤ l) (hg : 0 < g) (hc : 0 < c)
    (hq : q.Prime) (hU : U < q) (hprod : g*c=q*e) :
    |intervalSum l h g c U/(c.totient:ℝ) -
      (span l h/(c:ℝ))*B33PrincipalCofactor.coefficient g e U| ≤
      (g.divisors.card:ℝ)*U*c.divisors.card/(c.totient:ℝ) := by
  have hp : (0:ℝ) < c.totient := by exact_mod_cast Nat.totient_pos.mpr hc
  have hh : |intervalSum l h g c U -
      (span l h*(c.totient:ℝ)/(c:ℝ))*B33PrincipalCofactor.coefficient g e U| ≤
        (g.divisors.card:ℝ)*U*c.divisors.card := by
    rw [interval_expansion hl hg,←density_sum hq hU hprod,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _b ∈ g.divisors,(U:ℝ)*c.divisors.card := by
        apply sum_le_sum
        intro b hb
        rw [←mul_sub,abs_mul,←sum_sub_distrib]
        have hinner : |∑ d ∈ shortTags U b g,((moebius d:ℝ)*(count l h d c:ℝ)-
            (moebius d:ℝ)*density l h d c)| ≤ (U:ℝ)*c.divisors.card := by
          apply (abs_sum_le_sum_abs _ _).trans
          calc
            _ ≤ ∑ _d ∈ shortTags U b g,(c.divisors.card:ℝ) := by
              apply sum_le_sum
              intro d hd
              rw [←mul_sub,abs_mul]
              have hd₀ : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
              exact (mul_le_mul (B33Kernel.moebius_abs_le d) (density_error l h hd₀ hc)
                (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul]
              have hcard : (shortTags U b g).card ≤ U := by
                apply (card_filter_le _ _).trans
                simpa only [Nat.card_Icc,add_tsub_cancel_right] using Nat.div_le_self U b
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        simpa only [one_mul] using mul_le_mul (B33Kernel.moebius_abs_le b) hinner
          (abs_nonneg _) zero_le_one
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_assoc]
  rw [show intervalSum l h g c U/(c.totient:ℝ) -
      (span l h/(c:ℝ))*B33PrincipalCofactor.coefficient g e U =
      (intervalSum l h g c U -
        (span l h*(c.totient:ℝ)/(c:ℝ))*B33PrincipalCofactor.coefficient g e U)/(c.totient:ℝ) by
    field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hh hp.le

end
end B33PrincipalInterval

end

section

namespace B33ShiftCompatibility
open Finset B33BoxCount ArithmeticFunction

private theorem gcd_line {d e p q : ℕ} {a b : ℤ} (ha : (d:ℤ) ∣ a) (hb : (e:ℤ) ∣ b) :
    ((d.gcd e : ℕ):ℤ) ∣ (p:ℤ)*a+(q:ℤ)*b := by
  have hd : ((d.gcd e:ℕ):ℤ) ∣ (d:ℤ) := by exact_mod_cast Nat.gcd_dvd_left d e
  have he : ((d.gcd e:ℕ):ℤ) ∣ (e:ℤ) := by exact_mod_cast Nat.gcd_dvd_right d e
  exact dvd_add (dvd_mul_of_dvd_right (hd.trans ha) _) (dvd_mul_of_dvd_right (he.trans hb) _)

theorem six_gcd {n p q U d e f g lo hi : ℕ} {x y : ℤ × ℤ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpU : U < p) (hqU : U < q)
    (hd : d ∈ Icc 1 U) (he : e ∈ Icc 1 U) (hf : f ∈ Icc 1 U) (hg : g ∈ Icc 1 U)
    (hx : x ∈ box n p q d e lo hi lo hi) (hy : y ∈ box n p q f g lo hi lo hi) :
    ∃ k : ℤ, y.1-x.1 = (q:ℤ)*k ∧ x.2-y.2 = (p:ℤ)*k ∧
      ((d.gcd f:ℕ):ℤ) ∣ k ∧ ((e.gcd g:ℕ):ℤ) ∣ k ∧
      ((d.gcd e:ℕ):ℤ) ∣ (n:ℤ) ∧ ((f.gcd g:ℕ):ℤ) ∣ (n:ℤ) ∧
      ((d.gcd g:ℕ):ℤ) ∣ (n:ℤ)-p*q*k ∧ ((f.gcd e:ℕ):ℤ) ∣ (n:ℤ)+p*q*k ∧
      (p:ℤ)*q*|k| ≤ n ∧ (k = 0 ↔ x = y) := by
  obtain ⟨k,hk,hl,h1,h2,hw,h0⟩ := B33SquareShift.common_shift hp hq hpq hpU hqU hd he hf hg hx hy
  obtain ⟨_,hxL,hxd,hxe⟩ := mem_filter.mp hx
  obtain ⟨_,hyL,hyf,hyg⟩ := mem_filter.mp hy
  have hminus : (n:ℤ)-p*q*k = p*x.1+q*y.2 := by
    calc
      _ = (p:ℤ)*x.1+q*x.2-q*(p*k) := by rw [← hxL]; ring
      _ = _ := by rw [← hl]; ring
  have hplus : (n:ℤ)+p*q*k = p*y.1+q*x.2 := by
    calc
      _ = (p:ℤ)*x.1+q*x.2+p*(q*k) := by rw [← hxL]; ring
      _ = _ := by rw [← hk]; ring
  exact ⟨k,hk,hl,h1,h2,hxL ▸ gcd_line hxd hxe,hyL ▸ gcd_line hyf hyg,
    hminus ▸ gcd_line hxd hyg,hplus ▸ gcd_line hyf hxe,hw,h0⟩

theorem coprime_four_sign {d e f g : ℕ} (hde : d.Coprime e) (hdf : d.Coprime f)
    (hdg : d.Coprime g) (hef : e.Coprime f) (heg : e.Coprime g) (hfg : f.Coprime g) :
    moebius d * moebius e * moebius f * moebius g = moebius (d*e*f*g) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime
    ((hdg.mul_left heg).mul_left hfg),
    isMultiplicative_moebius.map_mul_of_coprime (hdf.mul_left hef),
    isMultiplicative_moebius.map_mul_of_coprime hde]

end B33ShiftCompatibility

end

section

namespace B33ShiftBudget
open Finset ArithmeticFunction B33SignedSquare B33OffShortShift B33TrueShift B33ShiftEnergy
open scoped Classical
noncomputable section

private theorem cost_nonneg (n m : ℕ) : 0 ≤ cost n m := mul_nonneg (sq_nonneg _) (sq_nonneg _)
private theorem w_nonneg (j : Pair) : 0 ≤ primeWeight j := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

theorem weight_at {n m : ℕ} (hm : m ∈ Ioo 0 n) (S : Finset Pair) :
    ∑ j ∈ S.filter (rowsAt n m),primeWeight j ≤ (Real.log n)^2 := by
  obtain ⟨hm₁,hm₂⟩ := mem_Ioo.mp hm
  have ht : 0 < n-m := by omega
  have hs : S.filter (rowsAt n m) ⊆ m.divisors.product (n-m).divisors := by
    intro j hj
    obtain ⟨h1,h2⟩ := (mem_filter.mp hj).2
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h1,hm₁.ne'⟩,Nat.mem_divisors.mpr ⟨h2,ht.ne'⟩⟩
  calc
    _ ≤ ∑ j ∈ m.divisors.product (n-m).divisors,primeWeight j :=
      sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => w_nonneg j)
    _ = (∑ d ∈ m.divisors,vonMangoldt d)*(∑ d ∈ (n-m).divisors,vonMangoldt d) := by
      rw [sum_mul_sum]
      exact sum_product _ _ primeWeight
    _ ≤ _ := by
      rw [vonMangoldt_sum,vonMangoldt_sum, sq]
      apply mul_le_mul
      · exact Real.log_le_log (by exact_mod_cast hm₁) (by exact_mod_cast hm₂.le)
      · exact Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast Nat.sub_le n m)
      · exact Real.log_nonneg (by exact_mod_cast ht)
      · exact Real.log_nonneg (by exact_mod_cast hm₁.trans hm₂)

theorem cost_total (n : ℕ) : ∑ m ∈ Ioo 0 n,cost n m ≤ (n:ℝ)*(harmonic n:ℝ)^15 := by
  let I := Ioo 0 n
  let J := Ioc 0 n
  let f := fun m : ℕ => n-m
  have hs : I ⊆ J := fun m hm => mem_Ioc.mpr ⟨(mem_Ioo.mp hm).1,(mem_Ioo.mp hm).2.le⟩
  have hs' : I.image f ⊆ J := by
    intro t ht
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨ha,hb⟩ := mem_Ioo.mp hm
    exact mem_Ioc.mpr ⟨by dsimp [f]; omega,Nat.sub_le _ _⟩
  have hinj : Set.InjOn f (I : Set ℕ) := by
    intro a ha b hb hab
    have h1 := (mem_Ioo.mp ha).2
    have h2 := (mem_Ioo.mp hb).2
    dsimp [f] at hab
    omega
  have hp (m : ℕ) : 0 ≤ (tau m)^4 := by positivity
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=fun m => (tau m)^4) hs (fun m _ _ => hp m)
  have h2 := sum_le_sum_of_subset_of_nonneg (f:=fun m => (tau m)^4) hs' (fun m _ _ => hp m)
  rw [sum_image hinj] at h2
  apply le_trans _ (B33DivisorMoment.sum_divisor_fourth_power_le n)
  calc
    _ ≤ ∑ m ∈ I,((tau m)^4+(tau (f m))^4)/2 := by
      apply sum_le_sum
      intro m hm
      unfold cost
      dsimp [f]
      nlinarith only [sq_nonneg ((tau m)^2-(tau (n-m))^2)]
    _ ≤ _ := by
      rw [← sum_div,sum_add_distrib]
      change _ ≤ ∑ m ∈ J,(tau m)^4
      linarith only [h1,h2]

theorem global_energy (n lo hi U : ℕ) (S : Finset Pair)
    (hS : ∀ j ∈ S, 0 < j.1 ∧ 0 < j.2) :
    (∑ j ∈ S,primeWeight j * ∑ x ∈ points n lo hi j,(point U x)^2) ≤
      (Real.log n)^2*((n:ℝ)*(harmonic n:ℝ)^15) := by
  let I := Ioo 0 n
  calc
    _ ≤ ∑ j ∈ S,primeWeight j * ∑ m ∈ I.filter (fun m => rowsAt n m j),cost n m := by
      apply sum_le_sum
      rintro ⟨p,q⟩ hj
      exact mul_le_mul_of_nonneg_left (row_energy n lo hi U p q (hS _ hj).1 (hS _ hj).2) (w_nonneg _)
    _ = ∑ m ∈ I, (∑ j ∈ S.filter (rowsAt n m),primeWeight j)*cost n m := by
      simp only [sum_filter,mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      exact sum_comm
    _ ≤ ∑ m ∈ I,(Real.log n)^2*cost n m :=
      sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (weight_at hm S) (cost_nonneg _ _))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (cost_total n) (sq_nonneg _)

theorem all_short_shifts (n lo hi U H : ℕ) (S : Finset Pair)
    (hS : ∀ j ∈ S, j.1.Prime ∧ j.2.Prime ∧ j.1 ≠ j.2) :
    (∑ j ∈ S,primeWeight j * |nearSum n lo hi U H j|) ≤
      (2*(H:ℝ)+1)*((Real.log n)^2*((n:ℝ)*(harmonic n:ℝ)^15)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (global_energy n lo hi U S
    fun j hj => ⟨(hS j hj).1.pos,(hS j hj).2.1.pos⟩) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  rintro ⟨p,q⟩ hj
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (near_energy _ _ _ _ _ _ _ (hS _ hj).1 (hS _ hj).2.1 (hS _ hj).2.2) (w_nonneg _)

end
end B33ShiftBudget

end

section

namespace B33LargeShared
open Finset B33BoxCount B33BoxDensity B33TrueShift B33OffShortShift
open scoped Classical
noncomputable section

def allowed (z G U : ℕ) := z.divisors.filter (fun r => G ≤ r ∧ r ≤ U)
def candidates (n lo hi p q z G U : ℕ) :=
  (allowed z G U).biUnion (fun r => box n p q r 1 lo hi lo hi)

theorem single (n lo hi p q r U : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : 0 < r) (hrU : r ≤ U) (hU : U < q) :
    ((box n p q r 1 lo hi lo hi).card : ℝ) ≤ 1 + ((n:ℝ)/(p*q))/r := by
  have hc := ((Nat.coprime_primes hp hq).mpr hpq).mul_left
    (B33PrimeRowKernel.coprime_below hq hU hr hrU).symm
  have hh := box_density_sharp n p q r 1 lo hi lo hi hp.pos hq.pos hr Nat.zero_lt_one
  have hs : span n p q lo hi lo hi = B33IntervalMain.width n lo hi p q := by
    unfold span B33IntervalMain.width
    push_cast
    apply max_comm
  simp only [mul_one,hc.gcd_eq_one,one_dvd,if_true,Nat.cast_one,hs] at hh
  have hw := (B33IntervalMain.densityLength_bounds n lo hi p q hp.pos hq.pos).2
  unfold B33IntervalMain.densityLength at hw
  have hdiv := div_le_div_of_nonneg_right hw (Nat.cast_nonneg r)
  rw [div_div, mul_comm (q:ℝ) (r:ℝ)] at hdiv
  linarith only [(abs_le.mp hh).2,hdiv]

theorem candidates_bound (n lo hi p q z G U : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hG : 0 < G) (hU : U < q) :
    ((candidates n lo hi p q z G U).card:ℝ) ≤ z.divisors.card*(1 + ((n:ℝ)/(p*q))/G) := by
  let F := fun r => box n p q r 1 lo hi lo hi
  let A := allowed z G U
  change (((A.biUnion F).card):ℝ) ≤ _
  calc
    _ ≤ ∑ r ∈ A,((F r).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _r ∈ A,(1 + ((n:ℝ)/(p*q))/G) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨h1,h2⟩ := (mem_filter.mp hr).2
      apply (single n lo hi p q r U hp hq hpq (hG.trans_le h1) h2 hU).trans
      refine add_le_add le_rfl ?_
      exact div_le_div_of_nonneg_left (by positivity : 0 ≤ (n:ℝ)/(p*q))
        (by exact_mod_cast hG : (0:ℝ) < G) (by exact_mod_cast h1 : (G:ℝ) ≤ r)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_filter_le _ _

theorem cross_hit {n lo hi p q d e f g G U : ℕ} {x y : Point}
    (hx : x ∈ box n p q d e lo hi lo hi) (hy : y ∈ box n p q f g lo hi lo hi)
    (hp : 0 < p) (hq : 0 < q) {k : ℤ} (hs : x.2-y.2=(p:ℤ)*k)
    (hg : G ≤ d.gcd g) (hU : d.gcd g ≤ U) :
    let z := (n:ℤ)-p*q*k
    0 < z ∧ x ∈ candidates n lo hi p q z.toNat G U := by
  obtain ⟨hxm,hxl,hxd,_⟩ := mem_filter.mp hx
  obtain ⟨hym,_,_,hyg⟩ := mem_filter.mp hy
  have h1 := lt_of_le_of_lt (Int.natCast_nonneg lo) (mem_Ioc.mp (mem_product.mp hxm).1).1
  have h2 := lt_of_le_of_lt (Int.natCast_nonneg lo) (mem_Ioc.mp (mem_product.mp hym).2).1
  change (p:ℤ)*x.1+q*x.2=n at hxl
  let z := (n:ℤ)-p*q*k
  have hz : z=(p:ℤ)*x.1+q*y.2 := by
    dsimp [z]
    calc
      _ = (p:ℤ)*x.1+q*x.2-q*(p*k) := by rw [←hxl]; ring
      _ = _ := by rw [←hs]; ring
  have hzpos : 0 < z := hz ▸ add_pos (mul_pos (by exact_mod_cast hp) h1) (mul_pos (by exact_mod_cast hq) h2)
  let r := d.gcd g
  have hra : (r:ℤ) ∣ x.1 := (show (r:ℤ) ∣ (d:ℤ) by exact_mod_cast Nat.gcd_dvd_left d g).trans hxd
  have hrb : (r:ℤ) ∣ y.2 := (show (r:ℤ) ∣ (g:ℤ) by exact_mod_cast Nat.gcd_dvd_right d g).trans hyg
  have hrz : (r:ℤ) ∣ (z.toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hzpos.le,hz]
    exact dvd_add (dvd_mul_of_dvd_right hra _) (dvd_mul_of_dvd_right hrb _)
  refine ⟨hzpos,mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by exact_mod_cast hrz,by omega⟩,
    hg,hU⟩,mem_filter.mpr ⟨hxm,hxl,hra,by simp⟩⟩⟩

end
end B33LargeShared

end

section

namespace B33CrossCount
open Finset B33SignedSquare B33OffShortShift B33TrueShift B33BoxCount B33LargeShared
open scoped Classical
noncomputable section

def step (p q : ℕ) (k : ℤ) (x : Point) : Point := (x.1+q*k,x.2-p*k)
def tags (U : ℕ) (x : Point) := (grid U).filter fun t => (t.1:ℤ) ∣ x.1 ∧ (t.2:ℤ) ∣ x.2
def commonTags (U G : ℕ) (x y : Point) (shifted : Bool) :=
  ((tags U x).product (tags U y)).filter fun t => G ≤ t.1.1.gcd (if shifted then t.2.2 else t.1.2)
def hits (n lo hi p q : ℕ) (k : ℤ) :=
  (points n lo hi (p,q)).filter (fun x => step p q k x ∈ points n lo hi (p,q))
def count (n lo hi U G p q : ℕ) (k : ℤ) (shifted : Bool) : ℕ :=
  ∑ x ∈ hits n lo hi p q k,(commonTags U G x (step p q k x) shifted).card

private theorem tags_bound {n lo hi U p q T : ℕ} {x : Point} (hx : x ∈ points n lo hi (p,q))
    (hT : ∀ a : ℕ, 0 < a → a ≤ hi → a.divisors.card ≤ T) : (tags U x).card ≤ T^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
  obtain ⟨ha₀,ha₁⟩ := mem_Ioc.mp ha
  obtain ⟨hb₀,hb₁⟩ := mem_Ioc.mp hb
  have hxa := (Int.natCast_nonneg lo).trans_lt ha₀
  have hxb := (Int.natCast_nonneg lo).trans_lt hb₀
  have hsub : tags U x ⊆ x.1.toNat.divisors.product x.2.toNat.divisors := by
    intro i hi'
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi').2
    apply mem_product.mpr
    constructor
    · apply Nat.mem_divisors.mpr
      exact ⟨by exact_mod_cast (show (i.1:ℤ) ∣ (x.1.toNat:ℤ) by rwa [Int.toNat_of_nonneg hxa.le]),by omega⟩
    · apply Nat.mem_divisors.mpr
      exact ⟨by exact_mod_cast (show (i.2:ℤ) ∣ (x.2.toNat:ℤ) by rwa [Int.toNat_of_nonneg hxb.le]),by omega⟩
  apply (card_le_card hsub).trans
  apply (Finset.card_product x.1.toNat.divisors x.2.toNat.divisors).le.trans
  rw [sq]
  exact Nat.mul_le_mul (hT _ (by omega) (by omega)) (hT _ (by omega) (by omega))

private theorem tagged {n lo hi U p q : ℕ} {x : Point} {i : Pair}
    (hx : x ∈ points n lo hi (p,q)) (hi' : i ∈ tags U x) :
    x ∈ box n p q i.1 i.2 lo hi lo hi :=
  mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1,(mem_filter.mp hi').2⟩

theorem fixed_shift (n lo hi U G p q T : ℕ) (k : ℤ) (shifted : Bool) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hG : 0 < G) (hU : U < q)
    (hT : ∀ a : ℕ, 0 < a → a ≤ hi → a.divisors.card ≤ T) :
    (count n lo hi U G p q k shifted:ℝ) ≤
      (((n:ℤ)-p*q*(if shifted then k else 0)).toNat.divisors.card:ℝ)*(1+((n:ℝ)/(p*q))/G)*(T:ℝ)^4 := by
  let z := ((n:ℤ)-p*q*(if shifted then k else 0)).toNat
  let V := hits n lo hi p q k
  let C := candidates n lo hi p q z G U
  let t := fun x => commonTags U G x (step p q k x) shifted
  let S := V.filter fun x => (t x).Nonempty
  have hsub : S ⊆ C := by
    intro x hx
    obtain ⟨hv,⟨i,hi'⟩⟩ := mem_filter.mp hx
    obtain ⟨hpnt,hy⟩ := mem_filter.mp hv
    obtain ⟨ht,hlarge⟩ := mem_filter.mp hi'
    obtain ⟨hxd,hyd⟩ := mem_product.mp ht
    have hd := (mem_Ioc.mp (mem_product.mp (mem_filter.mp hxd).1).1)
    have hrU (v : ℕ) := (Nat.le_of_dvd hd.1 (Nat.gcd_dvd_left i.1.1 v)).trans hd.2
    cases shifted
    · exact (cross_hit (tagged hpnt hxd) (tagged hpnt hxd) hp.pos hq.pos
        (k:=0) (by simp) hlarge (hrU _)).2
    · exact (cross_hit (tagged hpnt hxd) (tagged hy hyd) hp.pos hq.pos
        (k:=k) (by dsimp [step]; ring) hlarge (hrU _)).2
  have hbound (x) (hx : x ∈ S) : (t x).card ≤ T^4 := by
    obtain ⟨hx',hy⟩ := mem_filter.mp (mem_filter.mp hx).1
    apply (card_filter_le _ _).trans
    apply (Finset.card_product (tags U x) (tags U (step p q k x))).le.trans
    rw [show T^4=T^2*T^2 by ring]
    exact Nat.mul_le_mul (tags_bound hx' hT) (tags_bound hy hT)
  have hc : count n lo hi U G p q k shifted ≤ C.card*T^4 := by
    change ∑ x ∈ V,(t x).card ≤ _
    have same : (∑ x ∈ S,(t x).card) = ∑ x ∈ V,(t x).card :=
      sum_subset (filter_subset _ _) (fun x hx hn => by
        by_contra h
        exact hn (mem_filter.mpr ⟨hx,card_pos.mp (Nat.pos_of_ne_zero h)⟩))
    rw [←same]
    calc
      _ ≤ ∑ _x ∈ S,T^4 := sum_le_sum hbound
      _ = _ := by simp
      _ ≤ C.card*T^4 := Nat.mul_le_mul_right _ (card_le_card hsub)
  apply (show (count n lo hi U G p q k shifted:ℝ) ≤ (C.card:ℝ)*(T:ℝ)^4 by exact_mod_cast hc).trans
  exact mul_le_mul_of_nonneg_right (candidates_bound n lo hi p q z G U hp hq hpq hG hU) (by positivity)

end
end B33CrossCount

end

section

namespace B33WindowTranslate
open B33OffShortShift B33CrossCount

def tagged (p q d e f g : ℕ) (x : Point) (k : ℤ) : Prop :=
  (d:ℤ) ∣ x.1 ∧ (e:ℤ) ∣ x.2 ∧ (f:ℤ) ∣ x.1+q*k ∧ (g:ℤ) ∣ x.2-p*k

private theorem dvd_transport {m a b : ℤ} (h : m ∣ b-a) : m ∣ a ↔ m ∣ b := by
  constructor
  · intro ha; simpa only [sub_add_cancel] using dvd_add h ha
  · intro hb; simpa only [sub_sub_cancel] using dvd_sub hb h

theorem transport (p q d e f g : ℕ) (x : Point) (k k₀ s : ℤ)
    (hd : (d:ℤ) ∣ s) (he : (e:ℤ) ∣ s) (hf : (f:ℤ) ∣ s-(k-k₀)) (hg : (g:ℤ) ∣ s-(k-k₀)) :
    tagged p q d e f g x k ↔ tagged p q d e f g (step p q s x) k₀ := by
  have plus (r : ℤ) {m h : ℤ} (hh : m ∣ h) : m ∣ r*h := dvd_mul_of_dvd_right hh r
  unfold tagged step
  dsimp only
  apply and_congr
  · apply dvd_transport; convert plus (q:ℤ) hd using 1 <;> ring
  apply and_congr
  · apply dvd_transport; convert plus (-(p:ℤ)) he using 1 <;> ring
  apply and_congr
  · apply dvd_transport; convert plus (q:ℤ) hf using 1 <;> ring
  · apply dvd_transport; convert plus (-(p:ℤ)) hg using 1 <;> ring

theorem same_line (p q : ℕ) (x : Point) (s : ℤ) :
    (p:ℤ)*(step p q s x).1+q*(step p q s x).2=(p:ℤ)*x.1+q*x.2 := by
  unfold step; dsimp; ring

private theorem dvd_lcm {d f : ℕ} {a : ℤ} : ((d.lcm f:ℕ):ℤ) ∣ a ↔ (d:ℤ) ∣ a ∧ (f:ℤ) ∣ a := by
  simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Nat.lcm_dvd_iff]

theorem collapsed (p q d e f g : ℕ) (x : Point) (k V W : ℤ)
    (hbez : ((d:ℤ)*e)*V+((f:ℤ)*g)*W=1) :
    let s := (d:ℤ)*e*V*k
    tagged p q d e f g x k ↔
      ((d.lcm f:ℕ):ℤ) ∣ (step p q s x).1 ∧ ((e.lcm g:ℕ):ℤ) ∣ (step p q s x).2 := by
  dsimp only
  let s := (d:ℤ)*e*V*k
  have hs : s-k=-(f:ℤ)*(g*W*k) := by dsimp [s]; linear_combination k*hbez
  have h := transport p q d e f g x k 0 s
    ⟨(e:ℤ)*V*k,by dsimp [s]; ring⟩ ⟨(d:ℤ)*V*k,by dsimp [s]; ring⟩
    ⟨-(g:ℤ)*W*k,by rw [sub_zero,hs]; ring⟩ ⟨-(f:ℤ)*W*k,by rw [sub_zero,hs]; ring⟩
  rw [h]
  simp only [tagged,mul_zero,add_zero,sub_zero,dvd_lcm]
  tauto

theorem slopes (d e f g : ℕ) (V W : ℤ) (h₁ : 0 < d*e) (h₂ : 0 < f*g)
    (hbez : ((d:ℤ)*e)*V+((f:ℤ)*g)*W=1) :
    let v := (d:ℚ)*e*V
    let m := (d:ℚ)*f*(e*g)
    v/m=(V:ℚ)/(f*g) ∧ (v-1)/m= - (W:ℚ)/(d*e) := by
  dsimp only
  have hp := Nat.pos_of_mul_pos_left h₁
  have hp' := Nat.pos_of_mul_pos_right h₁
  have ht := Nat.pos_of_mul_pos_left h₂
  have ht' := Nat.pos_of_mul_pos_right h₂
  have hq : (d:ℚ)*e*V+f*g*W=1 := by exact_mod_cast hbez
  have hd : (d:ℚ) ≠ 0 := by positivity
  have he : (e:ℚ) ≠ 0 := by positivity
  have hf : (f:ℚ) ≠ 0 := by positivity
  have hg : (g:ℚ) ≠ 0 := by positivity
  constructor
  · field_simp <;> ring
  · rw [show (d:ℚ)*e*V-1= -(f*g*W) by linarith]
    field_simp
    <;> ring

end B33WindowTranslate

end

section

namespace B33SharedPeriod
open B33OffShortShift B33CrossCount B33WindowTranslate

theorem translate_progression (p q d e f g : ℕ) (x : Point) (base t l₀ l₁ c u v V W b : ℤ)
    (h₀ : l₀=c*u) (h₁ : l₁=c*v) (hbez : u*V+v*W=1)
    (hd : (d:ℤ) ∣ l₀) (he : (e:ℤ) ∣ l₀) (hf : (f:ℤ) ∣ l₁) (hg : (g:ℤ) ∣ l₁) :
    tagged p q d e f g x (base+c*b*t) ↔
      tagged p q d e f g (step p q (l₀*V*b*t) x) base := by
  have h : l₀*V*b*t - (base+c*b*t-base) = l₁*(-W*b*t) := by
    rw [h₀,h₁]
    linear_combination c*b*t*hbez
  exact transport _ _ _ _ _ _ _ _ _ _
    (hd.trans (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _))))
    (he.trans (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _ |>.trans (dvd_mul_right _ _))))
    (hf.trans ⟨_,h⟩) (hg.trans ⟨_,h⟩)

theorem inverse_before_division (N p q a b A z c P K : ℤ) (hinv : p*P+c*K=1) :
    c ∣ p*A*z+q*p*(a+b)-N ↔ c ∣ A*z-(N*P-q*(a+b)) := by
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨P*r+K*(A*z+q*(a+b)),?_⟩
    linear_combination P*hr - (A*z+q*(a+b))*hinv
  · rintro ⟨r,hr⟩
    refine ⟨p*r-N*K,?_⟩
    linear_combination p*hr + N*hinv

theorem reduce_factor (N q a b A z c V K : ℤ) (hinv : A*V+c*K=1)
    (D : ℤ) (hD : D ≠ 0) (hdiv : D ∣ N-q*(a+b)) :
    D*c ∣ D*A*z-(N-q*(a+b)) ↔
      D*c ∣ D*z - V*(N-q*(a+b)) := by
  obtain ⟨r,hr⟩ := hdiv
  rw [hr,show D*A*z-D*r=D*(A*z-r) by ring,show D*z-V*(D*r)=D*(z-V*r) by ring]
  simp only [mul_dvd_mul_iff_left hD]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨V*v+K*z,?_⟩
    linear_combination V*hv - z*hinv
  · rintro ⟨v,hv⟩
    refine ⟨A*v-K*r,?_⟩
    linear_combination A*hv + r*hinv

end B33SharedPeriod

end
