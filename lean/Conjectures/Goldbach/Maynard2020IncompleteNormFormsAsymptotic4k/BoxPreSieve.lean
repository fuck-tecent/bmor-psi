import Mathlib
import Conjectures.Goldbach.R32JohnstonThomas.BrunSieve
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.BrunPrimeBlocks
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WeightedLevelResidues
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.SelbergUpper

namespace MaynardBrunApprox

open Finset Filter R32JT
open scoped Topology

def truncation (u r : ℕ) : ℕ := u + 2*r

theorem truncation_mono (u : ℕ) : ∀ i j, i ≤ j → truncation u i ≤ truncation u j := by
  intro i j h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) u

theorem truncation_even {u : ℕ} (hu : Even u) (r : ℕ) : Even (truncation u r) :=
  hu.add (even_two_mul r)

theorem truncation_odd {u : ℕ} (hu : Odd u) (r : ℕ) : Odd (truncation u r) :=
  hu.add_even (even_two_mul r)

private theorem exp_layer :
    Real.exp ((42/100:ℝ)*(2+1001/1000)) ≤ 18/5 := by
  exact (exp_le_inv_pow64 (by norm_num)).trans (by norm_num)

private theorem scaled_factorial {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x^m / (m.factorial:ℝ) ≤ Real.exp (2*x) / (2:ℝ)^m := by
  rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div,mul_comm (x^m),←mul_pow]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

private theorem layer_ratio (u r : ℕ) :
    (18/5:ℝ)^(r+1) / 2^(truncation u r + 1) ≤ 2 * (1/2:ℝ)^u * (9/10:ℝ)^r := by
  calc
    _ = (9/5:ℝ)*(1/2:ℝ)^u*((18/5:ℝ)/(2^2))^r := by
      rw [truncation,pow_succ,pow_succ,pow_add,pow_mul,div_pow (1:ℝ) 2,
        div_pow (18/5:ℝ) (2^2),one_pow]
      ring
    _ ≤ _ := by
      rw [show (18/5:ℝ)/2^2=9/10 by norm_num]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (by positivity)

private theorem layer_error (S : Finset ℕ) (g : ℕ → ℝ) (u r : ℕ)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p ≤ 1/2000)
    (hS : ∑ p ∈ S, g p ≤ ((r+1:ℕ):ℝ) * (42/100)) :
    (∑ p ∈ S, g p)^(truncation u r+1) / ((truncation u r+1).factorial : ℝ) *
      (∏ p ∈ S, (1-g p)⁻¹) ≤ 2 * (1/2:ℝ)^u * (9/10:ℝ)^r := by
  let x := ∑ p ∈ S, g p
  let m := truncation u r + 1
  have hx : 0 ≤ x := sum_nonneg (fun p hp => (hg p hp).1)
  have hE : Real.exp (2*x+x*(1001/1000)) ≤ (18/5:ℝ)^(r+1) := by
    apply le_trans _ (pow_le_pow_left₀ (Real.exp_pos _).le exp_layer (r+1))
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    unfold x
    linarith only [hS]
  calc
    _ ≤ Real.exp (2*x)/2^m * Real.exp (x*(1001/1000)) :=
      mul_le_mul (scaled_factorial hx m) (prod_inv_one_sub_le_exp S g hg)
        (prod_nonneg (fun p hp => inv_nonneg.mpr (by linarith [(hg p hp).2]))) (by positivity)
    _ = Real.exp (2*x+x*(1001/1000)) / 2^m := by rw [Real.exp_add, div_mul_eq_mul_div]
    _ ≤ (18/5:ℝ)^(r+1) / 2^m := div_le_div_of_nonneg_right hE (by positivity)
    _ ≤ _ := layer_ratio u r

theorem main_term_error (I : ℕ → Finset ℕ) (R u : ℕ) (g : ℕ → ℝ)
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hg : ∀ p ∈ totalSet I R, 0 ≤ g p ∧ g p ≤ 1/2000)
    (hpref : ∀ r < R, (∑ p ∈ prefixSet I r, g p) ≤ ((r+1:ℕ):ℝ)*(42/100)) :
    |(∑ D ∈ (totalSet I R).powerset.filter (brunValid I (truncation u) R),
      (-1:ℝ)^D.card * (∏ p ∈ D, g p)) - ∏ p ∈ totalSet I R, (1-g p)| ≤
      20*(1/2:ℝ)^u * ∏ p ∈ totalSet I R, (1-g p) := by
  have hV : 0 ≤ ∏ p ∈ totalSet I R, (1-g p) :=
    prod_nonneg (fun p hp => by linarith [(hg p hp).2])
  have h := brun_main_term_error I (truncation u) R g hd (truncation_mono u)
    (fun p hp => ⟨(hg p hp).1,by linarith [(hg p hp).2]⟩)
  apply h.trans
  rw [mul_comm (20*(1/2:ℝ)^u)]
  apply mul_le_mul_of_nonneg_left _ hV
  have hgeom : ∑ r ∈ range R, (9/10:ℝ)^r ≤ 10 := by
    apply le_trans ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤9/10)
      (by norm_num)).sum_le_tsum (range R) (fun _ _ => by positivity))
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ ∑ r ∈ range R, 2*(1/2:ℝ)^u * (9/10:ℝ)^r := by
      apply sum_le_sum
      intro r hr
      have hr' := mem_range.mp hr
      exact layer_error _ g u r (fun p hp => hg p (subset_prefixSet_of_lt hr' hp)) (hpref r hr')
    _ ≤ 2*(1/2:ℝ)^u * 10 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

theorem error_tendsto_zero : Tendsto (fun u : ℕ => 20*(1/2:ℝ)^u) atTop (𝓝 0) := by
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (20:ℝ)

theorem prod_valid_le {I : ℕ → Finset ℕ} {u R : ℕ} {z γ : ℝ}
    (hz : 1 ≤ z) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hblock : ∀ r < R, ∀ p ∈ I r, (1:ℝ) ≤ p ∧ (p:ℝ) ≤ z^(γ^r))
    {D : Finset ℕ} (hD : D ∈ (totalSet I R).powerset.filter (brunValid I (truncation u) R)) :
    ((∏ p ∈ D, p : ℕ):ℝ) ≤ z^((u:ℝ)+2*γ/(1-γ)) := by
  rw [Nat.cast_prod]
  exact prod_valid_le_rpow (m1:=u) hz hγ0 hγ1 hd hblock
    (mem_powerset.mp (mem_filter.mp hD).1) (mem_filter.mp hD).2

end MaynardBrunApprox

namespace MaynardBrunSandwich

open Finset R32JT MaynardBrunBlocks MaynardWeightedResidues MaynardBrunApprox
open scoped Classical

noncomputable section

structure Supported (z Z : ℕ) (w : ℕ → ℝ) : Prop where
  small : ∀ d, |w d| ≤ 1
  support : ∀ d, w d ≠ 0 → d ∣ primorial z ∧ d ≤ Z

def euler (g : ℕ → ℝ) (z : ℕ) : ℝ := ∏ p ∈ Nat.primesLE z, (1-g p)

def MainEstimate (g : ℕ → ℝ) (z u T : ℕ) (w : ℕ → ℝ) : Prop :=
  |(∑ d ∈ Icc 1 T, w d * ArithmeticFunction.prodPrimeFactors g d) - euler g z| ≤
    20 * (1/2:ℝ)^u * euler g z

private def code (D : Finset ℕ × Finset ℕ) : ℕ := ∏ p ∈ D.1 ∪ D.2, p

private def weight (S : Finset ℕ) (V : Finset (Finset ℕ)) (d : ℕ) : ℝ :=
  if d ∈ (S.powerset ×ˢ V).image code then (-1:ℝ)^d.primeFactors.card else 0

private theorem code_factors {z : ℕ} {S P : Finset ℕ} (hun : S ∪ P = Nat.primesLE z)
    {D : Finset ℕ × Finset ℕ} (h₁ : D.1 ⊆ S) (h₂ : D.2 ⊆ P) :
    (code D).primeFactors = D.1 ∪ D.2 ∧ code D ∣ primorial z := by
  have hs : D.1 ∪ D.2 ⊆ Nat.primesLE z := by rw [← hun]; exact union_subset_union h₁ h₂
  refine ⟨Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primesLE (hs hp)),?_⟩
  rw [primorial_eq_prod_primesLE]
  exact prod_dvd_prod_of_subset _ _ id hs

private theorem code_injective {z : ℕ} {S P : Finset ℕ} {V : Finset (Finset ℕ)}
    (hun : S ∪ P = Nat.primesLE z) (hdis : Disjoint S P) (hsub : ∀ D ∈ V, D ⊆ P) :
    Set.InjOn code ↑(S.powerset ×ˢ V) := by
  have recover (D : Finset ℕ × Finset ℕ) (h : D ∈ S.powerset ×ˢ V) :
      D = ((code D).primeFactors ∩ S,(code D).primeFactors ∩ P) := by
    have hs := mem_powerset.mp (mem_product.mp h).1
    have hp := hsub _ (mem_product.mp h).2
    rw [(code_factors hun hs hp).1]
    apply Prod.ext
    · ext p
      simp only [mem_inter,mem_union]
      exact ⟨fun h => ⟨Or.inl h,hs h⟩,fun ⟨h₁,h₂⟩ => h₁.resolve_right
        (fun hp' => disjoint_left.mp hdis h₂ (hp hp'))⟩
    · ext p
      simp only [mem_inter,mem_union]
      exact ⟨fun h => ⟨Or.inr h,hp h⟩,fun ⟨h₁,h₂⟩ => h₁.resolve_left
        (fun hs' => disjoint_left.mp hdis (hs hs') h₂)⟩
  intro D hD E hE he
  exact (recover D hD).trans (by rw [he]; exact (recover E hE).symm)

private theorem weight_supported {z Z : ℕ} {S P : Finset ℕ} {V : Finset (Finset ℕ)}
    (hun : S ∪ P = Nat.primesLE z) (hsub : ∀ D ∈ V, D ⊆ P)
    (hsize : ∀ D ∈ S.powerset ×ˢ V, code D ≤ Z) : Supported z Z (weight S V) := by
  constructor
  · intro d
    unfold weight
    split <;> simp
  · intro d hd
    have hm : d ∈ (S.powerset ×ˢ V).image code := by
      by_contra hbad
      exact hd (ite_eq_right hbad)
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hm
    have h₁ := mem_powerset.mp (mem_product.mp hD).1
    have h₂ := hsub _ (mem_product.mp hD).2
    exact ⟨(code_factors hun h₁ h₂).2,hsize D hD⟩

private theorem expansion {z T : ℕ} {S P : Finset ℕ} {V : Finset (Finset ℕ)}
    (hun : S ∪ P = Nat.primesLE z) (hdis : Disjoint S P) (hsub : ∀ D ∈ V, D ⊆ P)
    (hsize : ∀ D ∈ S.powerset ×ˢ V, code D ≤ T) (g : ℕ → ℝ) :
    (∑ d ∈ Icc 1 T, weight S V d * ArithmeticFunction.prodPrimeFactors g d) =
      (∏ p ∈ S, (1-g p)) * ∑ D ∈ V, (-1:ℝ)^D.card * ∏ p ∈ D, g p := by
  have hcode (D : Finset ℕ × Finset ℕ) (hD : D ∈ S.powerset ×ˢ V) :
      (code D).primeFactors = D.1 ∪ D.2 ∧ 0 < code D := by
    obtain ⟨h₁,h₂⟩ := code_factors hun (mem_powerset.mp (mem_product.mp hD).1)
      (hsub _ (mem_product.mp hD).2)
    exact ⟨h₁,Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (primorial_ne_zero _) h₂)⟩
  have hsubset : (S.powerset ×ˢ V).image code ⊆ Icc 1 T := by
    intro d hd
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨(hcode D hD).2,hsize D hD⟩
  have hprod : ∏ p ∈ S, (1-g p) = ∑ A ∈ S.powerset, (-1:ℝ)^A.card * ∏ p ∈ A, g p := by
    simpa only [prod_const_one,mul_one] using prod_sub (fun _ => (1:ℝ)) g S
  rw [← sum_subset hsubset (fun d _ hd => by simp [weight,hd]),
    sum_image (code_injective hun hdis hsub),hprod,sum_product,sum_mul_sum]
  apply sum_congr rfl
  intro s hs
  apply sum_congr rfl
  intro t ht
  let D := (s,t)
  have hD : D ∈ S.powerset ×ˢ V := mem_product.mpr ⟨hs,ht⟩
  have hd : Disjoint D.1 D.2 := disjoint_of_subset_left (mem_powerset.mp (mem_product.mp hD).1)
    (disjoint_of_subset_right (hsub _ (mem_product.mp hD).2) hdis)
  have he := hcode D hD
  rw [weight,ite_eq_left (mem_image_of_mem _ hD),ArithmeticFunction.prodPrimeFactors_apply he.2.ne',
    he.1,card_union_of_disjoint hd,prod_union hd,pow_add]
  dsimp only [D]
  ring

private def hit (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

private theorem hit_product (n : ℕ) (P : Finset ℕ) :
    (∏ p ∈ P, (1-hit n p)) = if ∀ p ∈ P, ¬ p ∣ n then 1 else 0 := by
  have h (p : ℕ) : 1-hit n p = if ¬ p ∣ n then 1 else 0 := by
    by_cases hp : p ∣ n <;> simp [hit,hp]
  simp only [h,prod_boole]

private theorem hit_coprime (z n : ℕ) : euler (hit n) z = if (primorial z).Coprime n then 1 else 0 := by
  rw [euler, hit_product]
  have he : (∀ p ∈ Nat.primesLE z, ¬p ∣ n) ↔ (primorial z).Coprime n := by
    constructor
    · intro h
      by_contra hc
      obtain ⟨p,hp,hz,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact h p (Nat.mem_primesLE.mpr ⟨hp.dvd_primorial_iff.mp hz,hp⟩) hd
    · intro h p hp hd
      obtain ⟨hl,hpr⟩ := Nat.mem_primesLE.mp hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpr,hpr.dvd_primorial_iff.mpr hl,hd⟩) h
  simp only [he]

theorem sieveWeight_hit {z Z : ℕ} {w : ℕ → ℝ} (hw : Supported z Z w) (T n : ℕ) :
    sieveWeight w T n = ∑ d ∈ Icc 1 T, w d * ArithmeticFunction.prodPrimeFactors (hit n) d := by
  apply sum_congr rfl
  intro d _
  by_cases hz : w d = 0
  · simp [hz]
  have hs := (squarefree_primorial z).squarefree_of_dvd (hw.support d hz).1
  have hd' : d ∣ n ↔ ∀ p ∈ d.primeFactors, p ∣ n := by
    refine ⟨fun h _ hp => (Nat.dvd_of_mem_primeFactors hp).trans h,fun h => ?_⟩
    exact (Nat.prod_primeFactors_of_squarefree hs) ▸
      (prod_primes_dvd n (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime) h)
  rw [ArithmeticFunction.prodPrimeFactors_apply hs.ne_zero]
  unfold hit
  simp only [prod_boole,← hd',mul_ite,mul_one,mul_zero]

private theorem brun_pointwise (n : ℕ) (I : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ)
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hm : ∀ i j, i ≤ j → m i ≤ m j) :
    let P := totalSet I R
    let M := ∑ D ∈ P.powerset.filter (brunValid I m R), (-1:ℝ)^D.card * ∏ p ∈ D, hit n p
    ((∀ r < R, Even (m r)) → (∏ p ∈ P, (1-hit n p)) ≤ M) ∧
      ((∀ r < R, Odd (m r)) → M ≤ ∏ p ∈ P, (1-hit n p)) := by
  classical
  let f := fun (p : ℕ) (_ : Unit) => p ∣ n
  have hrow (D : Finset ℕ) (_ : D ∈ (totalSet I R).powerset.filter (brunValid I m R)) :
      |(∑ _ ∈ ({()} : Finset Unit).filter (fun a => ∀ p ∈ D, f p a), (1:ℝ)) -
        1 * (∏ p ∈ D, hit n p)| ≤ 0 := by
    simp only [sum_filter,sum_singleton,f,hit,prod_boole,one_mul,sub_self,abs_zero,le_refl]
  have h := brun_sieve_bounds {()} (fun _ => 1) f (fun _ _ => zero_le_one) I m R hd hm 1
    zero_le_one (hit n) (fun _ => 0) hrow
  simp only [sum_filter, sum_singleton, f, sum_const_zero, one_mul, add_zero, sub_zero] at h
  dsimp only
  rw [hit_product]
  simp only [sum_filter]
  exact h

private def lengthFactor (γ : ℝ) : ℕ := 4 + ⌈2*γ/(1-γ)⌉₊

private theorem length_exponent {u v : ℕ} (hu : 3 ≤ u) (hv : v ≤ 2*u+1) (γ : ℝ) :
    (v:ℝ) + 2*γ/(1-γ) + 1 ≤ ((lengthFactor γ * u:ℕ):ℝ) := by
  let L := ⌈2*γ/(1-γ)⌉₊
  have h : v + L + 1 ≤ (4+L)*u := by nlinarith
  calc
    _ ≤ ((v+L+1:ℕ):ℝ) := by
      push_cast
      exact add_le_add_left (add_le_add_right (Nat.le_ceil _) _) _
    _ ≤ _ := Nat.cast_le.mpr h

private def valid (I : ℕ → Finset ℕ) (R v : ℕ) : Finset (Finset ℕ) :=
  (totalSet I R).powerset.filter (brunValid I (truncation v) R)

private theorem valid_subset {I : ℕ → Finset ℕ} {R v : ℕ} (D : Finset ℕ) (hD : D ∈ valid I R v) :
    D ⊆ totalSet I R := mem_powerset.mp (mem_filter.mp hD).1

private theorem code_size {q z u v R : ℕ} {γ : ℝ} {I : ℕ → Finset ℕ}
    (hz : 1 ≤ z) (hq : primorial q ≤ z) (hu : 3 ≤ u) (hv : v ≤ 2*u+1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hblock : ∀ r < R, ∀ p ∈ I r, (1:ℝ) ≤ p ∧ (p:ℝ) ≤ (z:ℝ)^(γ^r))
    (hdis : Disjoint (Nat.primesLE q) (totalSet I R)) :
    ∀ D ∈ (Nat.primesLE q).powerset ×ˢ valid I R v, code D ≤ z^(lengthFactor γ * u) := by
  intro D hD
  obtain ⟨h₁,h₂⟩ := mem_product.mp hD
  have hsmall := mem_powerset.mp h₁
  have hdis' := disjoint_of_subset_left hsmall (disjoint_of_subset_right (valid_subset _ h₂) hdis)
  have hs : ∏ p ∈ D.1, p ≤ z := by
    apply le_trans _ hq
    apply Nat.le_of_dvd (primorial_pos _)
    rw [primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset _ _ id hsmall
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hb := prod_valid_le (u:=v) hz' hγ₀ hγ₁ hd hblock h₂
  rw [code,prod_union hdis',mul_comm]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (z:ℝ)^((v:ℝ)+2*γ/(1-γ)) * (z:ℝ) :=
      mul_le_mul hb (Nat.cast_le.mpr hs) (Nat.cast_nonneg _) (by positivity)
    _ = (z:ℝ)^((v:ℝ)+2*γ/(1-γ)+1) := (Real.rpow_add_one (by positivity : (z:ℝ) ≠ 0) _).symm
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hz' (length_exponent hu hv γ)).trans_eq
      (Real.rpow_natCast _ _)

private theorem small_and_large {q z R : ℕ} {I : ℕ → Finset ℕ} (hz : q ≤ z)
    (htot : totalSet I R = (Ioc q z).filter Nat.Prime) :
    Nat.primesLE q ∪ totalSet I R = Nat.primesLE z ∧ Disjoint (Nat.primesLE q) (totalSet I R) := by
  rw [htot]
  constructor
  · ext p
    simp only [mem_union,Nat.mem_primesLE,mem_filter,mem_Ioc]
    constructor
    · rintro (⟨hp,hpr⟩|⟨⟨_,hp⟩,hpr⟩)
      · exact ⟨hp.trans hz,hpr⟩
      · exact ⟨hp,hpr⟩
    · rintro ⟨hp,hpr⟩
      rcases le_or_gt p q with hq|hq
      · exact Or.inl ⟨hq,hpr⟩
      · exact Or.inr ⟨⟨hq,hp⟩,hpr⟩
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (Nat.mem_primesLE.mp h₁).1

private theorem combined_pointwise {z Z T q R v : ℕ} {I : ℕ → Finset ℕ}
    (hun : Nat.primesLE q ∪ totalSet I R = Nat.primesLE z)
    (hdis : Disjoint (Nat.primesLE q) (totalSet I R))
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hsize : ∀ D ∈ (Nat.primesLE q).powerset ×ˢ valid I R v, code D ≤ Z)
    (hT : Z ≤ T) (n : ℕ) :
    let w := weight (Nat.primesLE q) (valid I R v)
    (Even v → (if (primorial z).Coprime n then (1:ℝ) else 0) ≤ sieveWeight w T n) ∧
    (Odd v → sieveWeight w T n ≤ if (primorial z).Coprime n then (1:ℝ) else 0) := by
  intro w
  have hw : Supported z Z w := weight_supported hun valid_subset hsize
  have hD : ∀ D ∈ (Nat.primesLE q).powerset ×ˢ valid I R v, code D ≤ T :=
    fun D hD => (hsize D hD).trans hT
  rw [sieveWeight_hit hw, ←hit_coprime, euler, ←hun, prod_union hdis,
    show w = weight (Nat.primesLE q) (valid I R v) from rfl, expansion hun hdis valid_subset hD]
  have hs : 0 ≤ ∏ p ∈ Nat.primesLE q, (1-hit n p) := by rw [hit_product]; split <;> norm_num
  have h := brun_pointwise n I (truncation v) R hd (truncation_mono v)
  exact ⟨fun hv => mul_le_mul_of_nonneg_left (h.1 (fun r _ => truncation_even hv r)) hs,
    fun hv => mul_le_mul_of_nonneg_left (h.2 (fun r _ => truncation_odd hv r)) hs⟩

private theorem combined_main {z Z T q R u v : ℕ} {I : ℕ → Finset ℕ}
    (g : ℕ → ℝ) (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1)
    (hun : Nat.primesLE q ∪ totalSet I R = Nat.primesLE z)
    (hdis : Disjoint (Nat.primesLE q) (totalSet I R))
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hsmall : ∀ p ∈ totalSet I R, 0 ≤ g p ∧ g p ≤ 1/2000)
    (hpref : ∀ r < R, (∑ p ∈ prefixSet I r, g p) ≤ ((r+1:ℕ):ℝ)*(42/100))
    (hsize : ∀ D ∈ (Nat.primesLE q).powerset ×ˢ valid I R v, code D ≤ Z)
    (hT : Z ≤ T) (hu : u ≤ v) :
    MainEstimate g z u T (weight (Nat.primesLE q) (valid I R v)) := by
  let s := ∏ p ∈ Nat.primesLE q, (1-g p)
  let t := ∏ p ∈ totalSet I R, (1-g p)
  have hs : 0 ≤ s := prod_nonneg fun p hp => sub_nonneg.mpr (hg _ (Nat.prime_of_mem_primesLE hp)).2.le
  have ht : 0 ≤ t := prod_nonneg fun p hp => sub_nonneg.mpr (by linarith [(hsmall p hp).2])
  have hD : ∀ D ∈ (Nat.primesLE q).powerset ×ˢ valid I R v, code D ≤ T :=
    fun D hD => (hsize D hD).trans hT
  rw [MainEstimate,expansion hun hdis valid_subset hD,euler,←hun,prod_union hdis,←mul_sub,abs_mul,
    abs_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left (main_term_error I R v g hd hsmall hpref) hs).trans
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hu
  calc
    s * (20 * (1/2:ℝ)^v * t) = 20 * (1/2:ℝ)^v * (s*t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (mul_nonneg hs ht)

theorem brun_sandwich (g : ℕ → ℝ) (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p < 1)
    {K : ℝ} {Y₀ : ℕ} (hlocal : ∀ p ≥ Y₀, p.Prime → g p ≤ K/(p:ℝ)) :
    ∃ A z₀ : ℕ, 0 < A ∧ ∀ u : ℕ, 3 ≤ u → ∀ z : ℕ, z₀ ≤ z → ∃ wlo whi : ℕ → ℝ,
      Supported z (z^(A*u)) wlo ∧ Supported z (z^(A*u)) whi ∧
      ∀ T : ℕ, z^(A*u) ≤ T →
        (∀ n : ℕ, sieveWeight wlo T n ≤ (if (primorial z).Coprime n then (1:ℝ) else 0) ∧
          (if (primorial z).Coprime n then (1:ℝ) else 0) ≤ sieveWeight whi T n) ∧
        MainEstimate g z u T wlo ∧ MainEstimate g z u T whi := by
  obtain ⟨q,γ,hq,hγ₀,hγ₁,hblocks⟩ := exists_brun_prime_blocks g (fun p hp => (hg p hp).1) hlocal
  refine ⟨lengthFactor γ,max q (primorial q),by unfold lengthFactor; omega,?_⟩
  intro u hu z hz
  obtain ⟨hqz,hq'⟩ := max_le_iff.mp hz
  obtain ⟨R,I,hd,htot,hblock,hpref,hsmall⟩ := hblocks z hqz
  obtain ⟨hun,hdis⟩ := small_and_large hqz htot
  have hsize (v : ℕ) (hv : v ≤ 2*u+1) := code_size (by omega : 1 ≤ z) hq' hu hv hγ₀ hγ₁ hd hblock hdis
  have hlo := hsize (2*u+1) le_rfl
  have hhi := hsize (2*u) (Nat.le_succ _)
  refine ⟨_,_,weight_supported hun valid_subset hlo,weight_supported hun valid_subset hhi,?_⟩
  intro T hT
  refine ⟨fun n => ?_,combined_main g hg hun hdis hd hsmall hpref hlo hT (by omega),
    combined_main g hg hun hdis hd hsmall hpref hhi hT (by omega)⟩
  exact ⟨(combined_pointwise hun hdis hd hlo hT n).2 (odd_two_mul_add_one _),
    (combined_pointwise hun hdis hd hhi hT n).1 (even_two_mul _)⟩

end
end MaynardBrunSandwich

namespace MaynardBoxPreSieve

open Finset NumberField Filter MaynardMaximal MaynardCoefficientMinima MaynardFullLocalIdeals
open IncompleteNormTypeI MaynardSquarefree MaynardTypeILevel MaynardEdgeDivisibility
open MaynardWeightedResidues MaynardBrunSandwich MaynardSelbergUpper
open scoped Classical

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n m θ X z Z u T : ℕ}

def W (γ : 𝓞 K) (b : Fin m → ℤ) (X z : ℕ) (I : Ideal (𝓞 K)) : Finset (Fin m → ℤ) :=
  (coeffBox b X).filter fun x =>
    evalCoeffs m γ x ∈ I ∧ (primorial z).Coprime (Algebra.norm ℤ (evalCoeffs m γ x)).natAbs

def base (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (X : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  (X:ℝ)^m / ((coefficientLattice hn hm E I).toAddSubgroup.index:ℝ)

def mainTerm (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (X z : ℕ) (I : Ideal (𝓞 K)) : ℝ :=
  base hn hm E X I * euler (density n m θ) z

def weightedCount (γ : 𝓞 K) (b : Fin m → ℤ) (X T : ℕ) (I : Ideal (𝓞 K)) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 T, w d * (individualCount γ b X I d:ℝ)

def weightedMain (n m θ T : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 T, w d * density n m θ d

def weightError (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin m → ℤ) (X T : ℕ) (I : Ideal (𝓞 K)) (w : ℕ → ℝ) : ℝ :=
  weightedCount (rootInteger hn E) b X T I w - weightedMain n m θ T w * base hn hm E X I

theorem mainTerm_sum (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (X z : ℕ) (S : Finset (Ideal (𝓞 K))) :
    ∑ I ∈ S, mainTerm hn hm E X z I = euler (density n m θ) z * (X:ℝ)^m * mass hn hm E S := by
  rw [mass, mul_sum]
  apply sum_congr rfl
  intro I _
  unfold mainTerm base
  ring

omit [NumberField K] in
theorem individual_sandwich (γ : 𝓞 K) (b : Fin m → ℤ) (X : ℕ) (I : Ideal (𝓞 K))
    {wlo whi : ℕ → ℝ} (hs : ∀ y : ℕ,
      sieveWeight wlo T y ≤ (if (primorial z).Coprime y then (1:ℝ) else 0) ∧
      (if (primorial z).Coprime y then (1:ℝ) else 0) ≤ sieveWeight whi T y) :
    weightedCount γ b X T I wlo ≤ ((W γ b X z I).card:ℝ) ∧
      ((W γ b X z I).card:ℝ) ≤ weightedCount γ b X T I whi := by
  let A := (coeffBox b X).filter fun x => evalCoeffs m γ x ∈ I
  let v (x : Fin m → ℤ) := (Algebra.norm ℤ (evalCoeffs m γ x)).natAbs
  have he : ((W γ b X z I).card:ℝ) =
      ∑ x ∈ A, if (primorial z).Coprime (v x) then (1:ℝ) else 0 := by
    rw [sum_boole,show A = _ from rfl,filter_filter]
    rfl
  rw [weightedCount, weightedCount, ←sieveWeight_sum, ←sieveWeight_sum, he]
  exact ⟨sum_le_sum fun x _ => (hs (v x)).1,sum_le_sum fun x _ => (hs (v x)).2⟩

theorem weightedMain_estimate {w : ℕ → ℝ} (hw : Supported z Z w)
    (he : MainEstimate (density n m θ) z u T w) :
    |weightedMain n m θ T w - euler (density n m θ) z| ≤
      20*(1/2:ℝ)^u * euler (density n m θ) z := by
  have h : weightedMain n m θ T w =
      ∑ d ∈ Icc 1 T, w d * ArithmeticFunction.prodPrimeFactors (density n m θ) d := by
    apply sum_congr rfl
    intro d _
    by_cases hz : w d = 0
    · simp [hz]
    rw [density_prodPrimeFactors n m θ ((squarefree_primorial z).squarefree_of_dvd (hw.support d hz).1)]
  rw [h]
  exact he

theorem weightError_sum (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) →
      ∀ X : ℕ, 1 ≤ X → ∀ (b : Fin m → ℤ) (z Z : ℕ) (S : Finset (Ideal (𝓞 K))),
        S ⊆ levelIdeals K m σ X (primorial z) → ∀ w : ℕ → ℝ, Supported z Z w →
        (∑ I ∈ S, idealWeight B I * |weightError hn hm E b X ⌊(X:ℝ)^ρ⌋₊ I w|) ≤
          C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨C,hC,h⟩ := weighted_sieve_error_of_support hn hm E hm2 σ hσ hσm B
  refine ⟨C,hC,fun ρ hρ X hX b z Z S hS w hw => ?_⟩
  have hmem (I : Ideal (𝓞 K)) (hI : I ∈ S) (d : ℕ) (_ : d ∈ Icc 1 ⌊(X:ℝ)^ρ⌋₊)
      (hd : w d ≠ 0) : I ∈ levelIdeals K m σ X d := by
    obtain ⟨h₀,hcop,hN⟩ := (mem_levelIdeals K).mp (hS hI)
    exact (mem_levelIdeals K).mpr ⟨h₀,Nat.Coprime.of_dvd_left (hw.support d hd).1 hcop,hN⟩
  have hsum := h ρ hρ X hX b S (fun _ => w) (fun _ _ d _ => hw.small d) hmem
  dsimp only at hsum
  simp_rw [sieveWeight_sum] at hsum
  exact hsum

private theorem single_error (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin m → ℤ) (X : ℕ) (I : Ideal (𝓞 K)) {w : ℕ → ℝ} (hw : Supported z Z w)
    (he : MainEstimate (density n m θ) z u T w) :
    |weightedCount (rootInteger hn E) b X T I w - mainTerm hn hm E X z I| ≤
      20*(1/2:ℝ)^u * mainTerm hn hm E X z I + |weightError hn hm E b X T I w| := by
  have hb : 0 ≤ base hn hm E X I := by unfold base; positivity
  have h := mul_le_mul_of_nonneg_right (weightedMain_estimate hw he) hb
  have heq : weightedCount (rootInteger hn E) b X T I w - mainTerm hn hm E X z I =
      (weightedMain n m θ T w - euler (density n m θ) z) * base hn hm E X I +
      weightError hn hm E b X T I w := by unfold mainTerm weightError; ring
  rw [heq]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg hb]
  exact add_le_add (h.trans_eq (by unfold mainTerm; ring)) le_rfl

theorem box_individual_error (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (b : Fin m → ℤ) (X : ℕ) (I : Ideal (𝓞 K)) {wlo whi : ℕ → ℝ}
    (hlo : Supported z Z wlo) (hhi : Supported z Z whi)
    (hs : ∀ y : ℕ, sieveWeight wlo T y ≤ (if (primorial z).Coprime y then (1:ℝ) else 0) ∧
      (if (primorial z).Coprime y then (1:ℝ) else 0) ≤ sieveWeight whi T y)
    (hel : MainEstimate (density n m θ) z u T wlo) (heh : MainEstimate (density n m θ) z u T whi) :
    |((W (rootInteger hn E) b X z I).card:ℝ) - mainTerm hn hm E X z I| ≤
      20*(1/2:ℝ)^u * mainTerm hn hm E X z I +
        |weightError hn hm E b X T I wlo| + |weightError hn hm E b X T I whi| := by
  obtain ⟨hl,hh⟩ := individual_sandwich (rootInteger hn E) b X I hs
  have h₁ := (abs_le.mp (single_error hn hm E b X I hlo hel)).1
  have h₂ := (abs_le.mp (single_error hn hm E b X I hhi heh)).2
  rw [abs_le]
  constructor
  · linarith only [hl,h₁,abs_nonneg (weightError hn hm E b X T I whi)]
  · linarith only [hh,h₂,abs_nonneg (weightError hn hm E b X T I wlo)]

theorem weighted_box_presieve (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) (B : ℕ) :
    ∃ A z₀ : ℕ, ∃ C : ℝ, 0 < A ∧ 0 < C ∧ ∀ u : ℕ, 3 ≤ u → ∀ z : ℕ, z₀ ≤ z →
      ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) → ∀ X : ℕ, 1 ≤ X → z^(A*u) ≤ ⌊(X:ℝ)^ρ⌋₊ →
        ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))), S ⊆ levelIdeals K m σ X (primorial z) →
        (∑ I ∈ S, idealWeight B I *
          |((W (rootInteger hn E) b X z I).card:ℝ) - mainTerm hn hm E X z I|) ≤
          20*(1/2:ℝ)^u * (∑ I ∈ S, idealWeight B I * mainTerm hn hm E X z I) +
            C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  have hg (p : ℕ) (hp : p.Prime) : 0 ≤ density n m θ p ∧ density n m θ p < 1 := by
    obtain ⟨hl,hu⟩ := primeDensity_bounds (θ:=θ) hn (by omega : 0 < m) hm hp
    exact ⟨hl.le,hu⟩
  have hlocal (p : ℕ) (_ : 0 ≤ p) (hp : p.Prime) :
      density n m θ p ≤ (2*(n:ℝ)+(n:ℝ)^2)/(p:ℝ) :=
    primeDensity_le_inv hn hm2 hm hp
  obtain ⟨A,z₀,hA,hbrun⟩ := brun_sandwich (density n m θ) hg hlocal
  obtain ⟨C,hC,herr⟩ := weightError_sum hn hm E hm2 σ hσ hσm B
  refine ⟨A,z₀,2*C,hA,by positivity,fun u hu z hz ρ hρ X hX hT b S hS => ?_⟩
  obtain ⟨wl,wh,hwl,hwh,hs⟩ := hbrun u hu z hz
  let T := ⌊(X:ℝ)^ρ⌋₊
  obtain ⟨hs,hl,hh⟩ := hs T hT
  have hb := herr ρ hρ X hX b z (z^(A*u)) S hS
  let R (w : ℕ → ℝ) (I : Ideal (𝓞 K)) := idealWeight B I * |weightError hn hm E b X T I w|
  let V (I : Ideal (𝓞 K)) := idealWeight B I * mainTerm hn hm E X z I
  let D := (X:ℝ)^((m:ℝ) - σ/(16*m))
  calc
    _ ≤ ∑ I ∈ S, (20*(1/2:ℝ)^u * V I + R wl I + R wh I) := by
      apply sum_le_sum
      intro I _
      have h := box_individual_error hn hm E b X I hwl hwh hs hl hh
      apply (mul_le_mul_of_nonneg_left h (show 0 ≤ idealWeight B I by unfold idealWeight; positivity)).trans_eq
      unfold V R
      ring
    _ = 20*(1/2:ℝ)^u * (∑ I ∈ S, V I) + (∑ I ∈ S, R wl I) + ∑ I ∈ S, R wh I := by
      rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum]
    _ ≤ 20*(1/2:ℝ)^u * (∑ I ∈ S, V I) + C * D + C * D :=
      by exact add_le_add (add_le_add le_rfl (hb wl hwl)) (hb wh hwh)
    _ = _ := by unfold V D; ring

theorem box_presieve (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) :
    ∃ A z₀ : ℕ, ∃ C : ℝ, 0 < A ∧ 0 < C ∧ ∀ u : ℕ, 3 ≤ u → ∀ z : ℕ, z₀ ≤ z →
      ∀ ρ : ℝ, ρ ≤ σ/(16*(m:ℝ)*(m+1)) → ∀ X : ℕ, 1 ≤ X → z^(A*u) ≤ ⌊(X:ℝ)^ρ⌋₊ →
        ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))), S ⊆ levelIdeals K m σ X (primorial z) →
        (∑ I ∈ S, |((W (rootInteger hn E) b X z I).card:ℝ) - mainTerm hn hm E X z I|) ≤
          20*(1/2:ℝ)^u * euler (density n m θ) z * (X:ℝ)^m * mass hn hm E S +
            C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨A,z₀,C,hA,hC,h⟩ := weighted_box_presieve hn hm E hm2 σ hσ hσm 0
  refine ⟨A,z₀,C,hA,hC,fun u hu z hz ρ hρ X hX hT b S hS => ?_⟩
  have hc := h u hu z hz ρ hρ X hX hT b S hS
  simpa only [idealWeight,pow_zero,one_mul,mainTerm_sum,mul_assoc] using hc

theorem power_support {A u : ℕ} {τ ρ : ℝ} (hX : 1 ≤ X) (hτ : τ*((A*u:ℕ):ℝ) ≤ ρ) :
    ⌊(X:ℝ)^τ⌋₊^(A*u) ≤ ⌊(X:ℝ)^ρ⌋₊ := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) τ)) _).trans
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  exact Real.rpow_le_rpow_of_exponent_le hx hτ

theorem box_presieve_power (hn : 0 < n) (hm : m ≤ n) (E : RationalOrder n θ ≃ₐ[ℚ] K)
    (hm2 : 2 ≤ m) (σ : ℝ) (hσ : 0 < σ) (hσm : σ < m) :
    ∃ A : ℕ, ∃ C : ℝ, 0 < A ∧ 0 < C ∧ ∀ u : ℕ, 3 ≤ u →
      ∀ τ : ℝ, 0 < τ → τ*((A*u:ℕ):ℝ) ≤ σ/(16*(m:ℝ)*(m+1)) →
      ∀ᶠ X : ℕ in atTop,
        ∀ (b : Fin m → ℤ) (S : Finset (Ideal (𝓞 K))),
        S ⊆ levelIdeals K m σ X (primorial ⌊(X:ℝ)^τ⌋₊) →
        (∑ I ∈ S, |((W (rootInteger hn E) b X ⌊(X:ℝ)^τ⌋₊ I).card:ℝ) -
          mainTerm hn hm E X ⌊(X:ℝ)^τ⌋₊ I|) ≤
          20*(1/2:ℝ)^u * euler (density n m θ) ⌊(X:ℝ)^τ⌋₊ * (X:ℝ)^m * mass hn hm E S +
            C * (X:ℝ)^((m:ℝ) - σ/(16*m)) := by
  obtain ⟨A,z₀,C,hA,hC,h⟩ := box_presieve hn hm E hm2 σ hσ hσm
  refine ⟨A,C,hA,hC,fun u hu τ hτ hb => ?_⟩
  have ht := (tendsto_rpow_atTop hτ).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (z₀:ℝ),eventually_ge_atTop (1:ℕ)] with X hz hX
  exact h u hu _ (Nat.le_floor hz) _ le_rfl X hX (power_support hX hb)

end
end MaynardBoxPreSieve
