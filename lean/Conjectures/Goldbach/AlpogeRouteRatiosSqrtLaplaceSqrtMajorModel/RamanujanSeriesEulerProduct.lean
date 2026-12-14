import Mathlib

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

/- The finite-subset reindexing follows the verified module
AlpogeRouteRatiosPrincipalSingularSeriesNormalization.lean, lemma
PrincipalEulerNormalization.product_series, in Goldbach main c4cfa1fc.
Each squarefree coefficient is a product of signed local factors.
The finite correction at primes dividing N includes the factor 2 for even N. -/
open Finset ArithmeticFunction
namespace BinaryRamanujanEuler
noncomputable def u (N : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ N then (d:ℝ) else 0, by simp⟩
private lemma umult (N : ℕ) : (u N).IsMultiplicative := by
  constructor
  · simp [u]
  intro a b hab
  have hd : a*b ∣ N ↔ a ∣ N ∧ b ∣ N :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h,(dvd_mul_left b a).trans h⟩,
      fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases ha : a ∣ N <;> by_cases hb : b ∣ N <;> simp [u,hd,ha,hb]

noncomputable def c (q N : ℕ) : ℝ := ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
  (d:ℝ)*(ArithmeticFunction.moebius (q/d):ℝ)
noncomputable def a (N q : ℕ) : ℝ := if Squarefree q then c q N/(q.totient:ℝ)^2 else 0
noncomputable def W (N p : ℕ) : ℝ := if p.Prime then ((if p ∣ N then (p:ℝ) else 0)-1)/((p:ℝ)-1)^2 else 0

theorem factor {q : ℕ} (N : ℕ) (hq : Squarefree q) : a N q = ∏ p ∈ q.primeFactors, W N p := by
  classical
  let μ : ArithmeticFunction ℝ := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  have hμ : μ.IsMultiplicative := isMultiplicative_moebius.intCast
  have hc : c q N = (u N*μ) q := by
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d j => u N d * μ j),c,sum_filter]
    apply sum_congr rfl; intro d hd
    by_cases hh : d ∣ N <;> simp [u,μ,hh]
  have hnum := IsMultiplicative.prodPrimeFactors_add_of_squarefree (umult N) hμ hq
  rw [ArithmeticFunction.prodPrimeFactors_apply hq.ne_zero] at hnum
  have hφ : (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hq,
      Nat.div_self (Nat.pos_of_ne_zero hq.ne_zero),one_mul,Nat.cast_prod]
    exact prod_congr rfl (fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le)
  rw [a,ite_eq_left hq,hc,←hnum,hφ,←prod_pow,←prod_div_distrib]
  apply prod_congr rfl;intro p hp
  have hh := Nat.prime_of_mem_primeFactors hp
  rw [show (u N + μ) p = u N p + μ p from rfl]
  simp [W,hh,u,μ,ArithmeticFunction.moebius_apply_prime hh,sub_eq_add_neg]

theorem normW {N : ℕ} (hN : 0 < N) : Summable (fun p => ‖W N p‖) := by
  have hs := hasSum_zeta_two.summable.mul_left (4*((N:ℝ)+1))
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro p
  change ‖W N p‖ ≤ 4*((N:ℝ)+1)*(1/(p:ℝ)^2)
  by_cases hp : p.Prime
  · have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ht : 0 < (p:ℝ)-1 := by linarith
    have hn : |(if p ∣ N then (p:ℝ) else 0)-1| ≤ (N:ℝ)+1 := by
      split_ifs with h
      · rw [abs_of_nonneg ht.le];have he : (p:ℝ) ≤ N := by exact_mod_cast Nat.le_of_dvd hN h
        linarith
      · simp
    rw [W,ite_eq_left hp,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ((p:ℝ)-1))]
    calc
      _ ≤ ((N:ℝ)+1)/((p:ℝ)-1)^2 := div_le_div_of_nonneg_right hn (sq_nonneg _)
      _ ≤ _ := by
        have h : (p:ℝ)^2 ≤ 4*((p:ℝ)-1)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (show 0≤3*(p:ℝ)-2 by linarith)]
        rw [mul_one_div,div_le_div_iff₀ (sq_pos_of_pos ht) (sq_pos_of_pos (by linarith))]
        nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (N:ℝ)+1 by positivity)]
  · simp [W,hp]; positivity

theorem product_sum {N : ℕ} (hN : 0 < N) :
    HasSum (a N) (∏' p, (1+W N p)) := by
  classical
  have hf := summable_finsetProd_of_summable_norm (normW hN)
  rw [tprod_one_add hf]
  let G : Set ℕ := {n | Squarefree n}
  let i : G → Finset ℕ := fun n => n.val.primeFactors
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact (Nat.prod_primeFactors_of_squarefree x.property).symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (Nat.prod_primeFactors_of_squarefree y.property))
  have hz (s : Finset ℕ) (hs : s ∉ Set.range i) : ∏ p ∈ s, W N p = 0 := by
    by_contra hn
    have hp (p) (h : p ∈ s) : p.Prime := by
      by_contra hnp;exact hn (prod_eq_zero h (by simp [W,hnp]))
    let d := ∏ p ∈ s, p
    have hd : d.primeFactors = s := Nat.primeFactors_prod hp
    have hsq := Nat.squarefree_prod_primeFactors d
    rw [hd] at hsq
    exact hs ⟨⟨d,hsq⟩,hd⟩
  have hsum := (hi.hasSum_iff hz).mpr hf.hasSum
  apply (hasSum_subtype_iff_of_support_subset (s := G) (by
    intro n hn; by_contra hh; exact hn (by simp [a,show ¬Squarefree n from hh]))).mp
  exact hsum.congr_fun (fun n => factor N n.property)
end BinaryRamanujanEuler

open Finset Real
namespace BinaryRamanujanEuler

noncomputable def base (p : ℕ) : ℝ := if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1
private lemma base_mult : Multipliable base := by
  let v := fun p : ℕ => if p=2 then 0 else W 1 p
  have hv : Summable v := (normW (N:=1) (by decide)).of_norm_bounded (fun p => by
    by_cases h : p=2 <;> simp [v,h])
  have he (p : ℕ) : 1+v p = base p := by
    by_cases hp : p.Prime
    · by_cases h2 : p=2
      · subst p; norm_num [v,base]
      · have h : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
        have hd : ¬p ∣ 1 := fun hh => hp.ne_one (Nat.dvd_one.mp hh)
        simp [v,base,W,hp,h2,h,hp.ne_one,sub_eq_add_neg,div_eq_mul_inv]
    · by_cases h : p=2
      · subst p; exact (hp Nat.prime_two).elim
      · simp [v,base,W,hp,h]
  exact (Real.multipliable_one_add_of_summable hv).congr he

theorem normalized {N : ℕ} (hn : 2≤N) (heven : Even N) :
    (∏' p, (1+W N p)) =
      2*(∏' p, base p)*∏ p ∈ N.primeFactors.filter (fun p => 2<p), ((p:ℝ)-1)/((p:ℝ)-2) := by
  classical
  let T := N.primeFactors.filter (fun p => 2 < p)
  let S := insert 2 T
  let r := fun p : ℕ => if p=2 then (2:ℝ) else ((p:ℝ)-1)/((p:ℝ)-2)
  let corr := fun p : ℕ => if p ∈ S then r p else 1
  have hn0 : N ≠ 0 := by omega
  have heq (p : ℕ) : 1+W N p = base p*corr p := by
    by_cases h2 : p=2
    · subst p;have hd : 2 ∣ N := even_iff_two_dvd.mp heven
      norm_num [W,base,corr,r,S,hd]
    by_cases hp : p.Prime
    · have hp2 : 2<p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
      have hpr : (2:ℝ)<p := by exact_mod_cast hp2
      by_cases hd : p ∣ N
      · have hm : p∈T := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hn0⟩,hp2⟩
        simp only [W,ite_eq_left hp,ite_eq_left hd,base,ite_eq_left (And.intro hp hp2),corr,
          show p∈S from mem_insert_of_mem hm,ite_true,r,ite_eq_right h2]
        field_simp [show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith];ring
      · have hm : p∉S := by simp [S,T,h2,Nat.mem_primeFactors,hd]
        simp [W,base,corr,hp,hp2,hd,hm,sub_eq_add_neg,div_eq_mul_inv]
    · have hm : p∉S := by simp [S,T,h2,Nat.mem_primeFactors,hp]
      simp [W,base,corr,hp,hm]
  have hc : HasProd corr (∏ p ∈ S, corr p) := hasProd_prod_of_ne_finset_one (fun p hp => by simp [corr,hp])
  have hprod : (∏ p ∈ S, corr p) = 2*∏ p ∈ T, ((p:ℝ)-1)/((p:ℝ)-2) := by
    have ht : 2∉T := by simp [T]
    rw [show S=insert 2 T from rfl,prod_insert ht]
    have htwo : corr 2 = 2 := by simp [corr,S,r]
    rw [htwo];congr 1
    apply prod_congr rfl
    intro p hp
    have h2 : p≠2 := fun h => ht (h ▸ hp)
    simp [corr,show p ∈ S from mem_insert_of_mem hp,r,h2]
  calc
    _ = ∏' p, (base p*corr p) := tprod_congr heq
    _ = (∏' p,base p)*(∏ p ∈ S,corr p) := (base_mult.hasProd.mul hc).tprod_eq
    _ = _ := by rw [hprod];ring
end BinaryRamanujanEuler


theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtRamanujanSeriesEulerProduct : (by
  classical
  exact
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let c := fun (q N : ℕ) =>
      ∑ d ∈ q.divisors.filter (fun d => d ∣ N),
        (d : ℝ)*(ArithmeticFunction.moebius (q/d) : ℝ)
    let a := fun (q N : ℕ) =>
      if Squarefree q then c q N/(q.totient : ℝ)^2 else (0 : ℝ)
    ∀ N : ℕ, 2 ≤ N → Even N →
      Summable (fun k : ℕ => a (k+1) N) ∧ (∑' k : ℕ, a (k+1) N) = SS N) := by
  intro C₀ SS c a N hN hEven
  have hs := BinaryRamanujanEuler.product_sum (N:=N) (by omega)
  have hz : BinaryRamanujanEuler.a N 0 = 0 := by simp [BinaryRamanujanEuler.a, not_squarefree_zero]
  have htail := (summable_nat_add_iff 1).mpr hs.summable
  refine ⟨htail,?_⟩
  have he := hs.summable.tsum_eq_zero_add
  rw [hz,zero_add,hs.tsum_eq,BinaryRamanujanEuler.normalized hN hEven] at he
  exact he.symm

end LaplaceMajorModelPackage
