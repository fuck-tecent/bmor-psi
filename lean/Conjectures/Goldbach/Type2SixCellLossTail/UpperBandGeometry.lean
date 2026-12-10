import Mathlib
import Conjectures.Goldbach.FrontierType2B2B4
import Conjectures.Goldbach.FrontierGrhMediumZones

/- Adapted from the project proof FrontierType2B3B4, including the mixed-band sieve of xuanyou-li, PR 2489 (Apache-2.0). The lower endpoint of the divisor band here is the Vaughan cutoff itself. -/

namespace SixCellUpper
/- Selected from muxkin, Goldbach Research PR #2468, 3d9be84b446f4e30f46b52e1c83dc7e49e4535d9 (Apache-2.0). The shared grid and kernel bounds are from DyadicMixedB4Geometric in PR #2489. -/

/- Background sources are credited in the sections that use them. The Vaughan
hyperbola change of variables and the geometric estimates adapt openai/math
at revision 3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0).
The Ramanujan-sum identities adapt DFQDZZ's goldbach-proofs PR #316
at e4ab24712555ae8c2c926adf19d368a9fb392c35 (Apache-2.0). -/

section

open Filter Topology

namespace CornerFour

noncomputable section
def cutU (n : ℕ) := ⌊(n:ℝ)^(1/16:ℝ)⌋₊
def cutT (n : ℕ) := ⌊(n:ℝ)^(2/3:ℝ)⌋₊
def cutM (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊
def cutB (n : ℕ) := ⌊(n:ℝ)^(1/3:ℝ)⌋₊
def cutH (n : ℕ) := 256 * cutB n * (Nat.log 2 (n+2))^2

end
end CornerFour

end

section

namespace CornerFour
open Finset
noncomputable section

def harmonicBox (M : ℕ) : ℝ := ∑ d ∈ Icc 1 M,(d:ℝ)⁻¹
def invHit (q u : ℕ) : ℝ := if q∣u then (u:ℝ)⁻¹ else 0

theorem invHit_nonneg (q u : ℕ) : 0≤ invHit q u := by unfold invHit; split_ifs <;> positivity
theorem harmonicBox_nonneg (M : ℕ) : 0≤harmonicBox M := sum_nonneg fun _ _ => by positivity

theorem hitHarmonic (M q : ℕ) (hq : 0<q) :
    (∑ u ∈ Icc 1 M,invHit q u) ≤ (q:ℝ)⁻¹*harmonicBox M := by
  let S := Icc 1 (M/q)
  have hs : (Icc 1 M).filter (q∣·) = S.image (fun k => q*k) := by
    ext u
    constructor
    · intro h
      obtain ⟨huk,huq⟩ := mem_filter.mp h
      obtain ⟨k,rfl⟩ := huq
      obtain ⟨h1,h2⟩ := mem_Icc.mp huk
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨by cases k <;> simp_all,
        (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using h2)⟩,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hk1,by simpa [mul_comm] using (Nat.le_div_iff_mul_le hq).mp hk2⟩,dvd_mul_right _ _⟩
  unfold invHit
  rw [←sum_filter,hs,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)]
  simp only [Nat.cast_mul,mul_inv,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _)) (fun _ _ _ => by positivity)

theorem gcdHarmonic (M n : ℕ) (hn : 0<n) :
    (∑ q ∈ Icc 1 M, (q.gcd n:ℝ)*(q:ℝ)⁻¹) ≤ n.divisors.card*harmonicBox M := by
  have hb (q : ℕ) (hq : 0<q) :
      (q.gcd n:ℝ)*(q:ℝ)⁻¹ ≤ ∑ d ∈ n.divisors,(d:ℝ)*invHit d q := by
    have hg : q.gcd n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hn.ne'⟩
    have hsingle := single_le_sum (f:=fun d : ℕ => (d:ℝ)*invHit d q)
      (fun d hd => mul_nonneg (Nat.cast_nonneg _) (invHit_nonneg _ _)) hg
    simpa [invHit,Nat.gcd_dvd_left] using hsingle
  calc
    _ ≤ ∑ q ∈ Icc 1 M, ∑ d ∈ n.divisors,(d:ℝ)*invHit d q := sum_le_sum fun _ h => hb _ (mem_Icc.mp h).1
    _ = ∑ d ∈ n.divisors,(d:ℝ)*∑ q ∈ Icc 1 M,invHit d q := by rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ _ ∈ n.divisors,harmonicBox M := by
      apply sum_le_sum; intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hdR : (d:ℝ)≠0 := by exact_mod_cast hd0.ne'
      calc
        _ ≤ (d:ℝ)*((d:ℝ)⁻¹*harmonicBox M) := mul_le_mul_of_nonneg_left (hitHarmonic M d hd0) (by positivity)
        _ = _ := by field_simp
    _ = _ := by simp

theorem doubleDivisorBound (M : ℕ) (T : ℕ→ℝ) (hT : ∀ q,0≤T q) :
    (∑ u ∈ Icc 1 M, ∑ v ∈ Icc 1 M, ((∑ q ∈ (u.gcd v).divisors,T q)*(u:ℝ)⁻¹*(v:ℝ)⁻¹)) ≤
      (∑ q ∈ Icc 1 M,T q*(q:ℝ)⁻¹^2)*(harmonicBox M)^2 := by
  let S := Icc 1 M
  have he (u v : ℕ) (hu : u∈S) (hv : v∈S) :
      (∑ q ∈ (u.gcd v).divisors,T q)*(u:ℝ)⁻¹*(v:ℝ)⁻¹ =
        ∑ q ∈ S,T q*invHit q u*invHit q v := by
    have hu0 := (mem_Icc.mp hu).1
    have hg0 : 0<u.gcd v := Nat.gcd_pos_of_pos_left _ hu0
    have hdiv : (u.gcd v).divisors = S.filter (fun q => q∣u ∧ q∣v) := by
      ext q
      simp only [S,Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_gcd_iff,ne_eq, Nat.ne_of_gt hg0,not_false_eq_true,and_true]
      constructor
      · intro h; exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 hu0,(Nat.le_of_dvd hu0 h.1).trans (mem_Icc.mp hu).2⟩,h⟩
      · exact And.right
    rw [hdiv,sum_filter,sum_mul,sum_mul]
    apply sum_congr rfl
    intro q hq
    by_cases ha : q∣u <;> by_cases hb : q∣v <;> simp [invHit,ha,hb]
  calc
    _ = ∑ u ∈ S,∑ v ∈ S,∑ q ∈ S,T q*invHit q u*invHit q v := by
      exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => he u v hu hv
    _ = ∑ q ∈ S,T q*(∑ u ∈ S,invHit q u)^2 := by
      trans ∑ u ∈ S, ∑ q ∈ S,∑ v ∈ S,T q*invHit q u*invHit q v
      · exact sum_congr rfl fun _ _ => sum_comm
      · rw [sum_comm]
        apply sum_congr rfl; intro q hq
        simp only [sq,←mul_sum,←sum_mul]
        ring
    _ ≤ ∑ q ∈ S, T q*((q:ℝ)⁻¹*harmonicBox M)^2 := by
      apply sum_le_sum; intro q hq
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun u _ => invHit_nonneg q u)
        (hitHarmonic M q (mem_Icc.mp hq).1) 2) (hT q)
    _ = _ := by rw [sum_mul]; apply sum_congr rfl; intro q _; ring

end
end CornerFour

end

section

namespace CornerFour
open Finset
noncomputable section

def cornerLog (n : ℕ) : ℝ := 1+Real.log ((n:ℝ)+2)
def cornerCost (n M B H u v : ℕ) : ℝ :=
  (cornerLog n)^2 + (M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v) +
  (n:ℝ)/((u:ℝ)*v) *
    ((∑ q ∈ (u.gcd v).divisors.filter (·≤B),(q.gcd n:ℝ)*q/H) +
     ∑ q ∈ (u.gcd v).divisors.filter (B<·),(q.gcd n:ℝ))
theorem cornerCost_nonneg (n M B H u v : ℕ) : 0≤cornerCost n M B H u v := by
  unfold cornerCost; positivity

set_option maxHeartbeats 1000000 in
theorem cornerCost_sum (n M B H : ℕ) (hn : 0<n) (hB : 0<B) (hH : B≤H) :
    (∑ u ∈ Icc 1 M,∑ v ∈ Icc 1 M,cornerCost n M B H u v) ≤
     (M:ℝ)^2*(cornerLog n)^2 + (M:ℝ)^2*(harmonicBox M)^2 +
      ((n:ℝ)/B)*n.divisors.card*(harmonicBox M)^3 := by
  let X := Icc 1 M
  let D := fun (f : ℕ→ℝ) (u v : ℕ) => (∑ q ∈ (u.gcd v).divisors,f q)*(u:ℝ)⁻¹*(v:ℝ)⁻¹
  let f := fun q : ℕ => (q:ℝ)^2
  let t := fun q : ℕ => (q.gcd n:ℝ)*q
  have hbR : 0<(B:ℝ) := by exact_mod_cast hB
  have hHH : (B:ℝ)≤H := by exact_mod_cast hH
  have HA (u v : ℕ) (hu : u∈X) :
      cornerCost n M B H u v ≤ (cornerLog n)^2+(M:ℝ)*D f u v + ((n:ℝ)/B)*D t u v := by
    have hg : 0<u.gcd v := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp hu).1
    let s := (u.gcd v).divisors
    have hl : (u.gcd v:ℝ)^2 ≤ ∑ q ∈ s,f q := by
      exact single_le_sum (f:=f) (fun _ _ => sq_nonneg _) (Nat.mem_divisors.mpr ⟨dvd_rfl,hg.ne'⟩)
    have hk : (∑ q ∈ s.filter (·≤B),(q.gcd n:ℝ)*q/H)+(∑ q ∈ s.filter (B<·),(q.gcd n:ℝ)) ≤
        (∑ q ∈ s,t q)/B := by
      rw [sum_filter,sum_filter,←sum_add_distrib,sum_div]
      apply sum_le_sum
      intro q hq
      by_cases hqB : q≤B
      · simp only [hqB,not_lt.mpr hqB,ite_true,ite_false,add_zero,t]
        exact div_le_div_of_nonneg_left (by positivity) hbR hHH
      · simp only [hqB,lt_of_not_ge hqB,ite_true,ite_false,zero_add,t]
        apply (le_div_iff₀ hbR).mpr
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show B≤q by omega)) (by positivity)
    unfold cornerCost
    change (cornerLog n)^2+_+((n:ℝ)/_)* _ ≤ _
    have hl' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
      (inv_nonneg.mpr (Nat.cast_nonneg u))) (inv_nonneg.mpr (Nat.cast_nonneg v))) (Nat.cast_nonneg M)
    have hk' := mul_le_mul_of_nonneg_left hk (by positivity : 0≤(n:ℝ)/((u:ℝ)*v))
    have hmiddle : (M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v) ≤ (M:ℝ)*D f u v := by
      simpa only [D,s,div_eq_mul_inv,mul_inv,mul_assoc] using hl'
    calc
      _ ≤ (cornerLog n)^2+(M:ℝ)*D f u v + ((n:ℝ)/((u:ℝ)*v))*((∑ q ∈ s,t q)/B) :=
        by exact add_le_add (add_le_add le_rfl hmiddle) hk'
      _ = _ := by simp only [D,s,div_eq_mul_inv,mul_inv]; ring
  have hf := doubleDivisorBound M f (fun q => sq_nonneg _)
  have ht := doubleDivisorBound M t (fun q => by dsimp only [t]; positivity)
  have hF : (∑ q ∈ X,f q * (q:ℝ)⁻¹^2)=(M:ℝ) := by
    calc
      _ = ∑ _ ∈ X,(1:ℝ) := by
        apply sum_congr rfl; intro q hq; dsimp only [f]
        have hx : (q:ℝ)≠0 := by exact_mod_cast (show 0<q from (mem_Icc.mp hq).1).ne'
        field_simp
      _ = _ := by simp [X]
  have hT : (∑ q ∈ X,t q * (q:ℝ)⁻¹^2)≤n.divisors.card*harmonicBox M := by
    apply le_trans _ (gcdHarmonic M n hn)
    apply sum_le_sum; intro q hq; dsimp only [t]
    have hx : (q:ℝ)≠0 := by exact_mod_cast (show 0<q from (mem_Icc.mp hq).1).ne'
    exact le_of_eq (by field_simp)
  change _ ≤ (∑ q ∈ X,f q*_) * _ at hf
  rw [hF] at hf
  change _ ≤ (∑ q ∈ X,t q*_) * _ at ht
  have hτ := ht.trans (mul_le_mul_of_nonneg_right hT (sq_nonneg _))
  calc
    _ ≤ ∑ u ∈ X,∑ v ∈ X,((cornerLog n)^2+(M:ℝ)*D f u v+((n:ℝ)/B)*D t u v) :=
      sum_le_sum fun u hu => sum_le_sum fun v _ => HA u v hu
    _ = (M:ℝ)^2*(cornerLog n)^2+(M:ℝ)*(∑ u ∈ X,∑ v ∈ X,D f u v)+
          ((n:ℝ)/B)*(∑ u ∈ X,∑ v ∈ X,D t u v) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,X,Nat.card_Icc,Nat.add_sub_cancel]
      ring
    _ ≤ _ := by
      have ha := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg M)
      have hb := mul_le_mul_of_nonneg_left hτ (div_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg B))
      change (M:ℝ)*(∑ u ∈ X,∑ v ∈ X,D f u v) ≤ _ at ha
      change ((n:ℝ)/B)*(∑ u ∈ X,∑ v ∈ X,D t u v) ≤ _ at hb
      linarith

end
end CornerFour

end

section

namespace CornerFour
open Finset Filter
noncomputable section

theorem divisorPower (K : ℕ) (hK : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ n : ℕ, 0<n → (n.divisors.card:ℝ)^K ≤ C*n := by
  have hl := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) K (by norm_num : (1:ℝ)<2)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨E,hE⟩ := eventually_atTop.mp hl
  let c : ℝ := (2:ℝ)^K*((E:ℝ)+1)^K
  have hc : 1≤c := by
    dsimp [c]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E]))
  have small (e : ℕ) : ((e:ℝ)+1)^K ≤ c*(2:ℝ)^e := by
    by_cases he : e<E
    · have hle : ((e:ℝ)+1)^K ≤ ((E:ℝ)+1)^K := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show e+1≤E+1 by omega)) _
      have h2 : (1:ℝ)≤2^K := one_le_pow₀ (by norm_num)
      have h3 : (1:ℝ)≤2^e := one_le_pow₀ (by norm_num)
      exact hle.trans ((le_mul_of_one_le_left (by positivity) h2).trans (le_mul_of_one_le_right (by positivity) h3))
    · have hs := hE (e+1) (by omega)
      simp only [Function.comp_apply,Real.norm_eq_abs,Nat.cast_add,Nat.cast_one,abs_of_nonneg (pow_nonneg (by positivity : 0≤(e:ℝ)+1) K),abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (e+1)),one_mul,pow_succ] at hs
      rw [abs_of_nonneg (by positivity)] at hs
      have hK1 : (2:ℝ)≤2^K := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hK)
      have hE1 : (1:ℝ)≤((E:ℝ)+1)^K := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) E])
      have hc2 : (2:ℝ)≤c := hK1.trans (le_mul_of_one_le_right (by positivity) hE1)
      exact hs.trans (by nlinarith [mul_le_mul_of_nonneg_right hc2 (by positivity : 0≤(2:ℝ)^e)])
  let P : ℕ := 2^K
  refine ⟨c^P,one_le_pow₀ hc,?_⟩
  intro n hn
  have hprod : (∏ p ∈ n.primeFactors,(p:ℝ)^(n.factorization p))=n := by
    exact_mod_cast (by simpa [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne' :
      (∏ p ∈ n.primeFactors,p^(n.factorization p))=n)
  have hlocal (p : ℕ) (hp : p∈n.primeFactors) :
      ((n.factorization p:ℝ)+1)^K ≤ (if p<P then c else 1)*(p:ℝ)^(n.factorization p) := by
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with h
    · exact (small _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h2 _) (by linarith))
    · rw [one_mul]
      have he : ∀ e : ℕ,(e:ℝ)+1 ≤ (2:ℝ)^e := by
        intro e; induction e with
        | zero => norm_num
        | succ e ih => push_cast; rw [pow_succ]; linarith [show (0:ℝ)≤e by positivity]
      calc
        _ ≤ ((2:ℝ)^n.factorization p)^K := pow_le_pow_left₀ (by positivity) (he _) _
        _ = ((2:ℝ)^K)^n.factorization p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show 2^K≤p by omega)) _
  have hcount : ((n.primeFactors.filter (·<P)).card)≤P := by
    have : n.primeFactors.filter (·<P)⊆range P := fun _ h => mem_range.mpr (mem_filter.mp h).2
    simpa using card_le_card this
  have hfactor : (∏ p ∈ n.primeFactors, if p<P then c else 1)≤c^P := by
    rw [←prod_filter,prod_const]; exact pow_le_pow_right₀ hc hcount
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow]
  simp only [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p<P then c else 1)*(p:ℝ)^(n.factorization p) :=
      prod_le_prod₀ (fun _ _ => by positivity) hlocal
    _ ≤ _ := by rw [prod_mul_distrib,hprod]; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

end
end CornerFour

end

section

namespace CornerFour
open Finset Filter
noncomputable section

def cornerBudget (n M B H : ℕ) : ℝ :=
  ∑ u ∈ Icc 1 M,∑ v ∈ Icc 1 M,
    (u.divisors.card:ℝ)*v.divisors.card*(cornerLog n)^2*cornerCost n M B H u v

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
def wave (u l r : ℕ) (t : ℝ) : ℂ :=
  ∑ h ∈ Ioc l r, phase ((u*h:ℕ)*t)
def near (M g : ℕ) : Set ℝ :=
  {t | ∃ j : ℕ, j ≤ g ∧ |t-(j:ℝ)/g| ≤ 1/(4*(M:ℝ)*g)}
def wide (n B H : ℕ) : Set ℝ := {t | ∃ q a : ℕ, 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧
  |t-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)}
def osc (n u v l r k s : ℕ) (t : ℝ) : ℂ :=
  wave u l r t * wave v k s t * phase (-(n:ℝ)*t)
def annulus (n M g B H q : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 1/(4*(M:ℝ)*g) ∧ (B < q ∨ (H:ℝ)/(q*n) < |x|)

end
end CornerFour

end

section

/-!
The Vaughan estimate and its supporting development are adapted from OpenAI,
openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
lean/OAI/NumberTheory/EgyptianFractions (Apache License 2.0).
This version selects the declarations supporting the final estimate and adapts them
to version 4.36.0 of the proof assistant and its pinned Mathlib. Section comments identify upstream files.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/EgyptianFractions
-/

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanIdentity

namespace OAI
/-!
# Vaughan's identity with finite cutoffs

This file supplies an unconditional algebraic input to the analytic three-prime
route. Multiplication of arithmetic functions below is Dirichlet convolution.
No estimate for exponential sums over primes is assumed or asserted here.
-/

noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
  ArithmeticFunction.zeta

namespace Problem337.Vaughan

lemma abs_real_moebius_le_one (n : ℕ) :
    |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  change |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.VaughanHyperbola

namespace OAI
/-!
# Finite hyperbola reindexing for Vaughan sums

An exact finite change of variables from `n = a*b` to pairs of positive
integers below a hyperbola. The arbitrary weight version is suitable for
both rational additive characters and real-frequency exponential sums.
-/

noncomputable section
open scoped BigOperators

namespace Problem337.Vaughan

/-- Positive lattice points below the multiplicative hyperbola `a*b ≤ N`. -/
def hyperbola (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter (fun ab => ab.1 * ab.2 ≤ N)

@[simp] lemma mem_hyperbola {N a b : ℕ} :
    (a, b) ∈ hyperbola N ↔ 1 ≤ a ∧ 1 ≤ b ∧ a * b ≤ N := by
  change ((a, b) ∈ ((Finset.Icc 1 N).product (Finset.Icc 1 N)).filter
    (fun ab => ab.1 * ab.2 ≤ N)) ↔ _
  rw [Finset.mem_filter]
  have hm : (a, b) ∈ (Finset.Icc 1 N).product (Finset.Icc 1 N) ↔
      a ∈ Finset.Icc 1 N ∧ b ∈ Finset.Icc 1 N := Finset.mem_product
  rw [hm]
  simp only [Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hp⟩
    exact ⟨ha, hb, hp⟩
  · rintro ⟨ha, hb, hp⟩
    have haN : a ≤ N := (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp
    have hbN : b ≤ N := (Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans hp
    exact ⟨⟨⟨ha, haN⟩, ⟨hb, hbN⟩⟩, hp⟩

/-- The divisor-antidiagonal fibers partition the positive hyperbola exactly.
The summand may also depend on the product index `n`. -/
theorem sum_divisor_fibers {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → ℕ → A) :
    (∑ n ∈ Finset.Icc 1 N, ∑ ab ∈ n.divisorsAntidiagonal, F n ab.1 ab.2) =
      ∑ ab ∈ hyperbola N, F (ab.1 * ab.2) ab.1 ab.2 := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun x : Sigma (fun _n : ℕ => ℕ × ℕ) => x.2)
    (fun ab : ℕ × ℕ => (⟨ab.1 * ab.2, ab⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)))
  · rintro ⟨n, a, b⟩ hx
    obtain ⟨hn, hab⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hab
    apply mem_hyperbola.mpr
    change a * b = n at hprod
    change n ≠ 0 at hn0
    have hab0 : a * b ≠ 0 := by rw [hprod]; exact hn0
    exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul hab0),
      Nat.pos_of_ne_zero (right_ne_zero_of_mul hab0), by rw [hprod]; exact hnN⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos ha hb, hp⟩
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change (⟨a * b, (a, b)⟩ : Sigma (fun _n : ℕ => ℕ × ℕ)) = ⟨n, (a, b)⟩
    rw [hprod]
  · intro ab hab
    rfl
  · rintro ⟨n, a, b⟩ hx
    have hprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    change F n a b = F (a * b) a b
    rw [hprod]

/-- The hyperbola sum as ordinary nested integer intervals. The inner endpoint
is the natural-number quotient `N / a`; the outer interval excludes zero. -/
theorem sum_hyperbola_eq_nested {A : Type*} [AddCommMonoid A]
    (N : ℕ) (F : ℕ → ℕ → A) :
    (∑ ab ∈ hyperbola N, F ab.1 ab.2) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), F a b := by
  rw [Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun ab : ℕ × ℕ => (⟨ab.1, ab.2⟩ : Sigma (fun _a : ℕ => ℕ)))
    (fun x : Sigma (fun _a : ℕ => ℕ) => (x.1, x.2))
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb, hp⟩ := mem_hyperbola.mp hab
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨ha,
        (Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans hp⟩
    · apply Finset.mem_Icc.mpr
      exact ⟨hb, (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by simpa [mul_comm] using hp)⟩
  · rintro ⟨a, b⟩ hx
    obtain ⟨ha, hb⟩ := Finset.mem_sigma.mp hx
    obtain ⟨ha1, haN⟩ := Finset.mem_Icc.mp ha
    obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.mp hb
    change 1 ≤ a at ha1
    change 1 ≤ b at hb1
    change b ≤ N / a at hbN
    apply mem_hyperbola.mpr
    refine ⟨ha1, hb1, ?_⟩
    have hp := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mp hbN
    simpa [mul_comm] using hp
  · intro ab hab
    rfl
  · intro x hx
    rfl
  · intro ab hab
    rfl

end Problem337.Vaughan

end

end OAI

-- Upstream module OAI.NumberTheory.EgyptianFractions.GeometricCharacterBound

namespace OAI
noncomputable section

open scoped BigOperators

namespace Problem337

/-- Geometric cancellation on the complex unit circle. -/
theorem norm_geometric_sum_le_two_div {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1)
    (N : ℕ) : ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq hne, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_pow, hz]

/-- The elementary peak bound for a geometric kernel. -/
theorem norm_geometric_sum_le_card {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ (N : ℝ) := by
  calc
    ‖∑ j ∈ Finset.range N, z ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖z ^ j‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_pow, hz]

/-- The chord distance for a phase of period one. -/
theorem norm_exp_phase_sub_one (x : ℝ) :
    ‖Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) - 1‖ =
      2 * |Real.sin (Real.pi * x)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have heq : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [heq, Real.norm_eq_abs, abs_mul]
  norm_num

/-- Geometric cancellation expressed directly in terms of the phase sine. -/
theorem norm_geometric_phase_sum_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0)
    (N : ℕ) :
    ‖∑ j ∈ Finset.range N, (Complex.exp (Complex.I * (2 * Real.pi * x : ℝ))) ^ j‖ ≤
      1 / |Real.sin (Real.pi * x)| := by
  have habs : 0 < |Real.sin (Real.pi * x)| := abs_pos.2 hx
  have hne : Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) ≠ 1 := by
    intro h
    have hn := norm_exp_phase_sub_one x
    rw [h, sub_self, norm_zero] at hn
    linarith
  have hbound := norm_geometric_sum_le_two_div
    (Complex.norm_exp_I_mul_ofReal (2 * Real.pi * x)) hne N
  rw [norm_exp_phase_sub_one] at hbound
  convert hbound using 1
  field_simp

/-- Uniform lower bound for the sine away from both ends of a period. -/
theorem sin_pi_mul_lower_on_middle {δ x : ℝ} (hδ : 0 < δ)
    (hleft : δ ≤ x) (hright : x ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * x) := by
  have hx0 : 0 ≤ x := le_trans hδ.le hleft
  have hx1 : 0 ≤ 1 - x := by linarith
  by_cases hx : x ≤ 1 / 2
  · have hs := Real.mul_le_sin (x := Real.pi * x)
      (mul_nonneg Real.pi_pos.le hx0) (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [heq] at hs
    linarith
  · have hs := Real.mul_le_sin (x := Real.pi * (1 - x))
      (mul_nonneg Real.pi_pos.le hx1)
      (by nlinarith [Real.pi_pos])
    have heq : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [heq, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring,
      Real.sin_pi_sub] at hs
    linarith

end Problem337

end

end OAI

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

@[simp] theorem norm_phase' (x : ℝ) : ‖phase x‖=1 := by simp [phase, Complex.norm_exp]

theorem wave_cap (u l r : ℕ) (x : ℝ) : ‖wave u l r x‖ ≤ r := by
  unfold wave
  calc
    _ ≤ ∑ h∈Ioc l r,‖phase ((u*h:ℕ)*x)‖ := norm_sum_le _ _
    _ ≤ (r:ℝ) := by simp

theorem wave_sin (u l r : ℕ) (x : ℝ) (hs : Real.sin (Real.pi*(u*x))≠0) :
    ‖wave u l r x‖ ≤ 1/|Real.sin (Real.pi*(u*x))| := by
  let z := Complex.exp (Complex.I*((2*Real.pi*((u:ℝ)*x):ℝ):ℂ))
  have hz : ‖z‖=1 := Complex.norm_exp_I_mul_ofReal _
  have heq : wave u l r x = z^(l+1)*∑ j∈range (r-l),z^j := by
    have hs' : Ioc l r = Ico (l+1) (r+1) := by ext h; simp only [mem_Ioc,mem_Ico]; omega
    rw [wave,hs',sum_Ico_eq_sum_range,Nat.add_sub_add_right,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← pow_add]
    dsimp [z,phase]
    rw [← Complex.exp_nat_mul]
    push_cast; congr 1; ring
  rw [heq,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact OAI.Problem337.norm_geometric_phase_sum_le hs _

theorem wave_local (u l r : ℕ) (x : ℝ) (hu : 0<u) (hx : x≠0)
    (hs : (u:ℝ)*|x|≤1/2) : ‖wave u l r x‖ ≤ 1/((u:ℝ)*|x|) := by
  have hpos : 0<(u:ℝ)*|x| := mul_pos (by exact_mod_cast hu) (abs_pos.mpr hx)
  have hsin := OAI.Problem337.sin_pi_mul_lower_on_middle hpos (le_refl _) (by linarith)
  have heq : |Real.sin (Real.pi*((u:ℝ)*x))| = Real.sin (Real.pi*((u:ℝ)*|x|)) := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
      rw [abs_of_nonneg]
      rw [abs_of_nonneg h] at hsin hpos
      linarith
    · rw [abs_of_neg h] at hsin hpos ⊢
      simp only [mul_neg,Real.sin_neg] at hsin ⊢
      rw [abs_of_nonpos (by linarith)]
  have hsin' : (u:ℝ)*|x| ≤ |Real.sin (Real.pi*((u:ℝ)*x))| := by rw [heq]; linarith
  exact (wave_sin u l r x (abs_pos.mp (hpos.trans_le hsin'))).trans
    (one_div_le_one_div_of_le hpos hsin')

private theorem norm_osc_mul (n u v l r k s : ℕ) (x : ℝ) :
    ‖osc n u v l r k s x‖ = ‖wave u l r x‖*‖wave v k s x‖ := by simp [osc]

theorem annulus_budget (n M g B H q u v l r k s : ℕ)
    (hn : 0<n) (hH : 0<H) (hq : 0<q) (hg : 0<g) (hu : 0<u) (hv : 0<v)
    (huM : u≤M) (hvM : v≤M) (hru : r≤n/u) (hsv : s≤n/v) :
    ‖∫ x in (-(1:ℝ)/(4*(M:ℝ)*g))..(1/(4*(M:ℝ)*g)),
      {x:ℝ|annulus n M g B H q x}.indicator (osc n u v l r k s) x‖ ≤
      (2*Real.pi)*((n:ℝ)/((u:ℝ)*v))*(if q≤B then (q:ℝ)/H else 1) := by
  let W : ℝ := 1/(4*(M:ℝ)*g)
  let c : ℝ := if q≤B then (H:ℝ)/(q*n) else 1/n
  have hcp : 0<c := by dsimp [c]; split <;> positivity
  have hMp : 0<M := hu.trans_le huM
  have hWp : 0<W := by dsimp [W]; positivity
  have hu' : (0:ℝ)<u := by exact_mod_cast hu
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hr' : (r:ℝ) ≤ (n:ℝ)/u := (le_div_iff₀ hu').mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hu).mp hru)
  have hs' : (s:ℝ) ≤ (n:ℝ)/v := (le_div_iff₀ hv').mpr (by exact_mod_cast (Nat.le_div_iff_mul_le hv).mp hsv)
  let D : ℝ := 2/((u:ℝ)*v)
  have hD : 0<D := by dsimp [D]; positivity
  have point (x : ℝ) : ‖{x:ℝ|annulus n M g B H q x}.indicator (osc n u v l r k s) x‖ ≤ D*(c^2+x^2)⁻¹ := by
    by_cases hx : annulus n M g B H q x
    · rw [Set.indicator_of_mem (show x∈{x:ℝ|annulus n M g B H q x} from hx),norm_osc_mul]
      obtain ⟨hW,hax⟩ := hx
      change |x|≤W at hW
      have hscale (a : ℕ) (ha : a≤M) : (a:ℝ)*|x|≤1/2 := by
        have hh := (le_div_iff₀ (show 0<4*(M:ℝ)*g by positivity)).mp hW
        have hg' : (1:ℝ)≤g := by exact_mod_cast hg
        have ha' : (a:ℝ)≤M := by exact_mod_cast ha
        have hm : |x| *a ≤ |x| *M := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left hg' (mul_nonneg (abs_nonneg x) (Nat.cast_nonneg M))]
      have hcx : c≤|x| ∨ (q>B ∧ |x|≤c) := by
        by_cases hqB : q≤B
        · exact Or.inl (by simpa [c,hqB] using (hax.resolve_left (by omega)).le)
        · exact (le_total c |x|).imp_right fun h=>⟨by omega,h⟩
      have hden : 0 < c^2+x^2 := by positivity
      rw [← div_eq_mul_inv,le_div_iff₀ hden]
      rcases hcx with hcx|⟨hbig,hxc⟩
      · have hx0 := abs_pos.mp (hcp.trans_le hcx)
        have hu1 := wave_local u l r x hu hx0 (hscale u huM)
        have hv1 := wave_local v k s x hv hx0 (hscale v hvM)
        have h2 : c^2+x^2 ≤ 2*|x| ^2 := by nlinarith [sq_le_sq' (by linarith : -|x|≤c) hcx,sq_abs x]
        calc
          _ ≤ (1/((u:ℝ)*|x|))*(1/((v:ℝ)*|x|))*(2*|x| ^2) := by gcongr
          _ = D := by dsimp [D]; field_simp
      · have hc : c=1/(n:ℝ) := by simp [c,show ¬q≤B by omega]
        have hu1 := (wave_cap u l r x).trans hr'
        have hv1 := (wave_cap v k s x).trans hs'
        have h2 : c^2+x^2 ≤ 2*c^2 := by nlinarith [sq_le_sq' (by linarith [abs_nonneg x] : -c≤|x|) hxc,sq_abs x]
        calc
          _ ≤ ((n:ℝ)/u)*(n/v)*(2*c^2) := by gcongr
          _ = D := by rw [hc]; dsimp [D]; field_simp
    · rw [Set.indicator_of_notMem (show x∉{x:ℝ|annulus n M g B H q x} from hx),norm_zero]
      positivity
  have ic : Continuous (fun x:ℝ=>D*(c^2+x^2)⁻¹) := by fun_prop (disch:=intro x; positivity)
  rw [neg_div]
  apply (intervalIntegral.norm_integral_le_of_norm_le (show -W≤W by linarith)
    (Filter.Eventually.of_forall (fun x _ => point x)) (ic.intervalIntegrable _ _)).trans
  rw [intervalIntegral.integral_const_mul,integral_inv_sq_add_sq hcp.ne']
  have ht : Real.arctan (W/c)-Real.arctan (-W/c) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (W/c),Real.neg_pi_div_two_lt_arctan (-W/c)]
  calc
    _ ≤ D*(c⁻¹*Real.pi) := by gcongr
    _ = _ := by dsimp [D,c]; split <;> field_simp <;> ring
end
end CornerFour

end

section

namespace CornerFour
open Finset OAI.Problem337.Vaughan ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def muR (d : ℕ) : ℝ := (ArithmeticFunction.moebius d:ℝ)

def tau4 (U B m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => B<a ∧ U < m / a),
    (∑ d ∈ a.divisors.filter (fun d => U<d), muR d)*vonMangoldt (m/a)

private theorem mu_complement (U a : ℕ) (ha : 1<a) :
    (∑ d∈a.divisors.filter (fun d=>U<d),muR d) =
    -(∑ d∈a.divisors.filter (fun d=>d≤U),muR d) := by
  have hz : (∑ d∈a.divisors,muR d)=0 := by
    change (∑ d∈a.divisors, (μ : ArithmeticFunction ℝ) d)=0
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne (by omega)]
  have h := sum_filter_add_sum_filter_not a.divisors (fun d=>U<d) muR
  simpa only [not_lt, hz, add_eq_zero_iff_eq_neg] using h

private theorem nested {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ→ℕ→A) :
    (∑ n∈Icc 1 N, ∑ a∈n.divisors, f a (n/a)) =
    ∑ a∈Icc 1 N, ∑ b∈Icc 1 (N/a),f a b := by
  calc
    _ = ∑ n∈Icc 1 N, ∑ ab∈n.divisorsAntidiagonal, f ab.1 ab.2 :=
      sum_congr rfl (fun n _=> (Nat.sum_divisorsAntidiagonal f).symm)
    _ = _ := (sum_divisor_fibers N (fun _ a b=> f a b)).trans (sum_hyperbola_eq_nested N f)

private theorem nestedR {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℕ→ℕ→A) :
    (∑ n∈Icc 1 N, ∑ a∈n.divisors, f a (n/a)) =
    ∑ b∈Icc 1 N, ∑ a∈Icc 1 (N/b),f a b := by
  calc
    _ = ∑ n∈Icc 1 N, ∑ ab∈n.divisorsAntidiagonal, f ab.1 ab.2 :=
      sum_congr rfl (fun n _=> (Nat.sum_divisorsAntidiagonal f).symm)
    _ = ∑ n∈Icc 1 N, ∑ b∈n.divisors, f (n/b) b :=
      sum_congr rfl (fun n _=> Nat.sum_divisorsAntidiagonal' f)
    _ = _ := nested N (fun b a=>f a b)

theorem expansion (n U B : ℕ) (hB : 1≤B) (w : ℕ→ℂ) :
    (∑ m∈range (n+1),(tau4 U B m:ℂ)*w m) =
    -(∑ b∈Ioc U (n/(B+1)), ∑ d∈Icc 1 U,
        ((muR d*vonMangoldt b:ℝ):ℂ)*∑ h∈Ioc (B/d) (n/(b*d)), w (b*d*h)) := by
  classical
  have hs : range (n+1) = insert 0 (Icc 1 n) := by ext k; simp; omega
  rw [hs,sum_insert (by simp)]
  simp only [tau4,Nat.divisors_zero,Finset.filter_empty,Finset.sum_empty,Complex.ofReal_zero,zero_mul,zero_add]
  let f (a b : ℕ) : ℂ := if B<a ∧ U<b then
    ((∑ d∈a.divisors.filter (fun d=>d≤U), (muR d*vonMangoldt b:ℝ)):ℝ)*w (a*b) else 0
  have h1 : ∀ m∈Icc 1 n,
      ((∑ a∈m.divisors.filter (fun a=>B<a ∧ U < m / a),
      (∑ d∈a.divisors.filter (fun d=>U<d),muR d)*vonMangoldt (m/a):ℝ):ℂ)*w m =
      -(∑ a∈m.divisors,f a (m/a)) := by
    intro m hm
    rw [Complex.ofReal_sum,sum_mul,← sum_neg_distrib,sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases h : B<a ∧ U < m / a
    · simp only [h,f,mu_complement U a (by omega),sum_mul,neg_mul,Complex.ofReal_neg]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp
    · simp [f,h]
  rw [sum_congr rfl h1,sum_neg_distrib,nestedR]
  congr 1
  have hsub : Ioc U (n/(B+1)) ⊆ Icc 1 n := by
    intro b hb
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hb
    exact mem_Icc.mpr ⟨by omega,hr.trans (Nat.div_le_self ..)⟩
  rw [← sum_subset hsub (f:=fun b=> ∑ a∈Icc 1 (n/b),f a b) (by
    intro b hb hno
    apply sum_eq_zero
    intro a ha
    obtain ⟨hb1,_⟩ := mem_Icc.mp hb
    obtain ⟨_,ha2⟩ := mem_Icc.mp ha
    have hab := (Nat.le_div_iff_mul_le hb1).mp ha2
    have hm : ¬(B<a ∧ U<b) := by
      rintro ⟨ha,hu⟩
      exact hno (mem_Ioc.mpr ⟨hu,(Nat.le_div_iff_mul_le (by omega)).mpr
        (by simpa [mul_comm] using (Nat.mul_le_mul_right b ha).trans hab)⟩)
    simp [f,hm])]
  apply sum_congr rfl
  intro b hb
  obtain ⟨hUb,hBn⟩ := mem_Ioc.mp hb
  have hb1 : 0<b := by omega
  let term (d h : ℕ) : ℂ := if B<d*h ∧ d≤U then
    ((muR d*vonMangoldt b:ℝ):ℂ)*w (b*d*h) else 0
  have inner (a : ℕ) : f a b = ∑ d∈a.divisors,term d (a/d) := by
    dsimp [f]
    by_cases hBa : B<a
    · simp only [hUb,hBa,and_self,ite_true,Complex.ofReal_sum,sum_mul,sum_filter]
      apply sum_congr rfl
      intro d hd
      have had := (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
      dsimp [term]
      rw [had]
      by_cases hdU : d≤U
      · simp [hBa,hdU, mul_comm a b, mul_assoc b,had]
      · simp [hBa,hdU]
    · simp only [hBa,false_and,ite_false]
      apply Eq.symm
      apply sum_eq_zero
      intro d hd
      simp [term,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd),hBa]
  simp_rw [inner]
  rw [nested]
  have dterm (d : ℕ) (hd : 0<d) :
      (∑ h∈Icc 1 (n/b/d),term d h) =
        if d≤U then ((muR d*vonMangoldt b:ℝ):ℂ)*∑ h∈Ioc (B/d) (n/(b*d)), w (b*d*h)
        else 0 := by
    by_cases hU : d≤U
    · simp only [hU,ite_true,mul_sum]
      have eqs : Ioc (B/d) (n/(b*d)) = (Icc 1 (n/b/d)).filter (fun h=>B<d*h) := by
        ext h
        simp only [mem_Ioc,mem_filter,mem_Icc,Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul hd]
        constructor
        · rintro ⟨h1,h2⟩
          exact ⟨⟨by by_contra!; simp_all,h2⟩,by simpa [mul_comm] using h1⟩
        · rintro ⟨⟨_,h2⟩,h1⟩
          exact ⟨by simpa [mul_comm] using h1,h2⟩
      simp [eqs,sum_filter,term,hU]
    · simp [hU,term]
  rw [sum_congr rfl (fun d hd=>dterm d (mem_Icc.mp hd).1)]
  rw [← sum_filter]
  apply sum_subset_zero_on_sdiff
  · intro d hd
    obtain ⟨hmem,hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hmem).1,hle⟩
  · intro d hmem
    obtain ⟨hd,hno⟩ := mem_sdiff.mp hmem
    obtain ⟨hd1,hdU⟩ := mem_Icc.mp hd
    have hlarge : n / b < d := by
      by_contra! hh
      exact hno (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1,hh⟩,hdU⟩)
    have he : n/(b*d)=0 := by rw [← Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlarge
    simp [he]
  · intro d hd
    rfl
end
end CornerFour

end

section

namespace CornerFour
open Finset OAI.Problem337.Vaughan MeasureTheory
noncomputable section

theorem wideMeas' (n B H : ℕ) : MeasurableSet (wide n B H) := by
  unfold wide
  simp only [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  by_cases h : 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q
  · rcases h with ⟨h1,h2,h3,h4⟩
    simp only [h1,h2,h3,true_and]
    have he : {x : ℝ | a.Coprime q ∧ |x-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)} =
        {x : ℝ | |x-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)} := by
      ext x; exact ⟨And.right,And.intro h4⟩
    rw [he]
    exact measurableSet_le (f:=fun t : ℝ => |t-(a:ℝ)/q|) (g:=fun _ : ℝ => (H:ℝ)/((q:ℝ)*n)) (by fun_prop) measurable_const
  · have he : {t : ℝ | 1≤q ∧ q≤B ∧ a≤q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (H:ℝ)/((q:ℝ)*n)} = ∅ := by
      ext t; simp; tauto
    rw [he]; exact MeasurableSet.empty

def freq4 (n U T : ℕ) (t : ℝ) : ℂ :=
  ∑ m∈range (n+1), (tau4 U T m:ℂ)*phase ((m:ℝ)*t)
def J4 (n U T B H : ℕ) : ℂ := ∫ t in (0:ℝ)..1, (wide n B H)ᶜ.indicator
  (fun x=>freq4 n U T x * freq4 n U T x * phase (-(n:ℝ)*x)) t
def atom (n B H u v l r k s : ℕ) : ℂ := ∫ t in (0:ℝ)..1,
  (wide n B H)ᶜ.indicator (osc n u v l r k s) t
def pairs (n U T : ℕ) := (Ioc U (n/(T+1))) ×ˢ (Icc 1 U)
def step (i : ℕ×ℕ) := i.1*i.2
def cf (i : ℕ×ℕ) : ℂ := ((muR i.2*ArithmeticFunction.vonMangoldt i.1:ℝ):ℂ)

theorem pairs_le_fibers (n U T M : ℕ) (hm : n/(T+1)*U ≤ M)
    (f : ℕ→ℝ) (hf : ∀ m, 0≤f m) :
    ∑ i∈pairs n U T,f (step i) ≤ ∑ m∈Icc 1 M, (m.divisors.card:ℝ)*f m := by
  have hsub : pairs n U T ⊆ hyperbola M := by
    rintro ⟨b,d⟩ hi
    obtain ⟨hb,hd⟩ := mem_product.mp hi
    obtain ⟨hu,hbn⟩ := mem_Ioc.mp hb
    obtain ⟨hd1,hdU⟩ := mem_Icc.mp hd
    exact mem_hyperbola.mpr ⟨by omega,hd1,(Nat.mul_le_mul hbn hdU).trans hm⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun i=>f (step i)) hsub (fun i _ _=>hf _)).trans_eq
  change (∑ ab∈hyperbola M,f (ab.1*ab.2))=_
  rw [←sum_divisor_fibers M (fun m _ _=>f m)]
  apply sum_congr rfl
  intro m _
  rw [Nat.sum_divisorsAntidiagonal (fun _ _=>f m)]
  simp

theorem cf_bound (n U T : ℕ) {i : ℕ×ℕ} (hi : i∈pairs n U T) :
    ‖cf i‖ ≤ 1+Real.log ((n:ℝ)+2) := by
  have hb := mem_Ioc.mp (mem_product.mp hi).1
  have hbn := hb.2.trans (Nat.div_le_self ..)
  have hlog := Real.log_le_log (show 0<(i.1:ℝ) by exact_mod_cast (show 0 < i.1 by omega))
    (show (i.1:ℝ)≤(n:ℝ)+2 by exact_mod_cast (by omega : i.1≤n+2))
  have hm : |muR i.2|≤1 := abs_real_moebius_le_one _
  rw [cf,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc
    _ ≤ 1*ArithmeticFunction.vonMangoldt i.1 := by gcongr
    _ ≤ _ := by linarith [ArithmeticFunction.vonMangoldt_le_log (n:=i.1)]

end
end CornerFour

end
section

namespace CornerFour
open Finset GoldbachExplicitModeledMajor
open scoped ComplexConjugate
noncomputable section

def peakRam (n q : ℕ) : ℂ := ∑ a∈(range q).filter (fun a => a.Coprime q),
  CornerFour.phase (-(n:ℝ)*((a:ℝ)/q))

private theorem peakRam_conj (n q : ℕ) : peakRam n q = conj (GoldbachExplicitModeledMajor.ram q n) := by
  unfold peakRam ram
  rw [map_sum]
  apply sum_congr rfl
  intro a _
  unfold CornerFour.phase GoldbachExplicitModeledMajor.phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem peakRam_le (n q : ℕ) : ‖peakRam n q‖ ≤ (q.gcd n:ℝ) := by
  rw [peakRam_conj,Complex.norm_conj]
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp [ram]
  | prime_pow p j hp =>
    cases j with
    | zero => simp [ram_one]
    | succ j =>
      rw [ram_primePower _ _ _ hp]
      by_cases h : p^(j+1) ∣ n
      · have hd : p^j ∣ n := (pow_dvd_pow p (by omega : j≤j+1)).trans h
        rw [if_pos h,if_pos hd,Nat.gcd_eq_left h]
        have hle : p^j ≤ p^(j+1) := Nat.pow_le_pow_right hp.pos (by omega)
        rw [← Nat.cast_sub hle,Complex.norm_natCast]
        exact_mod_cast Nat.sub_le _ _
      · rw [if_neg h,zero_sub,norm_neg]
        by_cases hd : p^j∣n
        · rw [if_pos hd,Complex.norm_natCast]
          exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n (pow_pos hp.pos _))
            (Nat.dvd_gcd (pow_dvd_pow p (by omega : j≤j+1)) hd)
        · simp [hd]
  | coprime q r hq hr hc iq ir =>
    rw [ram_mul (by omega) (by omega) hc, norm_mul, Nat.gcd_comm (q*r) n,
      Nat.Coprime.gcd_mul n hc,Nat.cast_mul,Nat.gcd_comm n q,Nat.gcd_comm n r]
    exact mul_le_mul iq ir (norm_nonneg _) (by positivity)

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

theorem nearMeas' (M g : ℕ) : MeasurableSet (near M g) := by
  unfold near
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j≤g
  · simp only [hj,true_and]
    exact measurableSet_le (f:=fun t:ℝ=>|t-(j:ℝ)/g|) (g:=fun _=>1/(4*(M:ℝ)*g)) (by fun_prop) measurable_const
  · simp [hj]

theorem assemble_atom (n M B H u v l r k s : ℕ) (hn : 0<n) (hH : 0<H) (hu : 0<u)
    (hv : 0<v) (huM : u≤M) (hvM : v≤M) (hru : r≤n/u) (hsv : s≤n/v)
    (C : ℝ) (hC : 0≤C)
    (away : (∫ t in (0:ℝ)..1, (near M (u.gcd v))ᶜ.indicator
          (fun x=>‖wave u l r x*wave v k s x‖) t) ≤
          C*((cornerLog n)^2+(M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v)))
    (peak : (∫ t in (0:ℝ)..1, (near M (u.gcd v) ∩ (wide n B H)ᶜ).indicator
          (osc n u v l r k s) t) = ∑ q∈(u.gcd v).divisors, peakRam n q*
          ∫ x in (-(1:ℝ)/(4*(M:ℝ)*(u.gcd v)))..(1/(4*(M:ℝ)*(u.gcd v))),
            {x:ℝ|annulus n M (u.gcd v) B H q x}.indicator (osc n u v l r k s) x) :
    ‖atom n B H u v l r k s‖ ≤ (C+2*Real.pi)*cornerCost n M B H u v := by
  classical
  let g := u.gcd v
  let N := near M g
  let D := (wide n B H)ᶜ
  let P := osc n u v l r k s
  let W := 1/(4*(M:ℝ)*g)
  let E (q : ℕ) := ∫ x in (-W)..W, {x:ℝ|annulus n M g B H q x}.indicator P x
  let f (q : ℕ) := if q≤B then (q.gcd n:ℝ)*q/H else (q.gcd n:ℝ)
  let R := (n:ℝ)/((u:ℝ)*v)
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ hu
  have hN : MeasurableSet N := nearMeas' ..
  have hD : MeasurableSet D := (wideMeas' ..).compl
  have contP : Continuous P := by unfold P osc wave phase; fun_prop
  have hint (S : Set ℝ) (hs : MeasurableSet S) : IntervalIntegrable (S.indicator P) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (contP.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hs
  have splitP : atom n B H u v l r k s = (∫ t in (0:ℝ)..1, (N∩D).indicator P t)+
        ∫ t in (0:ℝ)..1,(Nᶜ∩D).indicator P t := by
    rw [←intervalIntegral.integral_add (hint _ (hN.inter hD)) (hint _ (hN.compl.inter hD))]
    apply intervalIntegral.integral_congr; intro x _
    change D.indicator P x = _
    by_cases ha:x∈N <;> by_cases hb:x∈D <;> simp [ha,hb]
  have far : ‖∫ t in (0:ℝ)..1,(Nᶜ∩D).indicator P t‖ ≤
      C*((cornerLog n)^2+(M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v)) := by
    apply LE.le.trans _ away
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · apply Filter.Eventually.of_forall
      intro x _
      change ‖(Nᶜ∩D).indicator P x‖ ≤ Nᶜ.indicator _ x
      by_cases ha:x∈N <;> by_cases hb:x∈D <;> simp [ha,hb,P,osc] <;> positivity
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hc : Continuous (fun x=>‖wave u l r x*wave v k s x‖) := by unfold wave phase; fun_prop
      exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator hN.compl
  have area (q : ℕ) (hq : q∈g.divisors) : ‖peakRam n q*E q‖ ≤ (2*Real.pi*R)*f q := by
    have ha := annulus_budget n M g B H q u v l r k s hn hH (Nat.pos_of_mem_divisors hq) hg hu hv huM hvM hru hsv
    rw [neg_div] at ha
    change ‖E q‖≤_*R*_ at ha
    rw [norm_mul]
    apply (mul_le_mul (peakRam_le n q) ha (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq
    dsimp [f]
    split <;> ring
  have sumnear : ‖∫ t in (0:ℝ)..1,(N∩D).indicator P t‖≤(2*Real.pi*R)*∑ q∈g.divisors,f q := by
    change (∫ t in (0:ℝ)..1,(N∩D).indicator P t)=_ at peak
    rw [neg_div] at peak
    rw [peak,mul_sum]
    exact (norm_sum_le ..).trans (sum_le_sum area)
  have hadd : ∑ q∈g.divisors, f q =
      (∑ q∈g.divisors.filter (·≤B),(q.gcd n:ℝ)*q/H) +
        ∑ q∈g.divisors.filter (B<·),(q.gcd n:ℝ) := by
    simp only [sum_filter,←sum_add_distrib]
    apply sum_congr rfl; intro q _
    by_cases h:q≤B <;> simp [f,h,show B<q ↔ ¬q≤B by omega]
  have hsum : 0≤∑ q∈g.divisors,f q := by
    apply sum_nonneg; intro q _; dsimp [f]; split <;> positivity
  have hR : 0≤R := by dsimp [R]; positivity
  have hbase : 0≤(cornerLog n)^2+(M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v) := by positivity
  rw [splitP]
  apply (norm_add_le ..).trans
  apply (add_le_add sumnear far).trans
  unfold cornerCost
  change _ ≤ (C+2*Real.pi)*(_+R*_)
  rw [← hadd]
  nlinarith only [mul_nonneg hC (mul_nonneg hR hsum),mul_nonneg Real.pi_pos.le hbase]

end
end CornerFour

end

section

/- The elementary rational separation and reduced-fraction uniqueness arguments adapt
ChiyodaMomo01 (PR #1923, b0820ebb68754bebd52ee5512cbdf2ebd85677dd) and wzhxzkk
(93d33090fdfc93fb272dde08cb463f3bff3c64ce), goldbach-proofs, Apache-2.0. -/
namespace CornerFour
open Finset MeasureTheory
noncomputable section

def peakR (M g : ℕ) : ℝ := 1/(4*(M:ℝ)*g)
def nearCell (n M g B H q a : ℕ) : Set ℝ :=
  {t | annulus n M g B H q (t-(a:ℝ)/q)}
def numSet (q : ℕ) := (range (q+1)).filter (fun a => a.Coprime q)

private theorem centerSep {a b q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (h : a*r ≠ b*q) : 1/((q:ℝ)*r) ≤ |(a:ℝ)/q-b/r| := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [show (a:ℝ)/q-b/r = (a*r-b*q)/(q*r) by field_simp, abs_div,
    abs_of_pos (mul_pos hq' hr')]
  apply (div_le_div_iff_of_pos_right (mul_pos hq' hr')).mpr
  rcases lt_or_gt_of_ne h with hab | hba
  · have hgap : (a:ℝ)*r+1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [neg_le_abs ((a:ℝ)*r-b*q)]
  · have hgap : (b:ℝ)*q+1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt hba
    linarith [le_abs_self ((a:ℝ)*r-b*q)]

private theorem centerEq {a b q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ha : a.Coprime q) (hb : b.Coprime r) (he : a*r=b*q) : q=r ∧ a=b := by
  have h₁ : q ∣ a*r := he ▸ Nat.dvd_mul_left q b
  have h₂ : r ∣ b*q := he.symm ▸ Nat.dvd_mul_left r a
  have eq := Nat.dvd_antisymm (ha.symm.dvd_of_dvd_mul_left h₁) (hb.symm.dvd_of_dvd_mul_left h₂)
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq he⟩

private theorem centerOfGrid (j g : ℕ) (hg : 0<g) (hj : j≤g) :
    ∃ q ∈ g.divisors, ∃ a ∈ numSet q, (j:ℝ)/g=(a:ℝ)/q := by
  let z := j.gcd g
  have hz : 0 < z := Nat.gcd_pos_of_pos_right j hg
  have hd : z ∣ g := Nat.gcd_dvd_right j g
  have hjd : z ∣ j := Nat.gcd_dvd_left j g
  have hq : 0 < g/z := Nat.div_pos (Nat.le_of_dvd hg hd) hz
  refine ⟨g/z,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,hg.ne'⟩,j/z,?_,?_⟩
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj)),
      Nat.coprime_div_gcd_div_gcd hz⟩
  · apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    exact_mod_cast (show j*(g/z)=(j/z)*g from calc
      j*(g/z) = ((j/z)*z)*(g/z) := by rw [Nat.div_mul_cancel hjd]
      _ = (j/z)*((g/z)*z) := by ring
      _ = (j/z)*g := by rw [Nat.div_mul_cancel hd])

private theorem gridOfCenter {g q a : ℕ} (hq : q ∈ g.divisors) (ha : a ∈ numSet q) :
    ∃ j ≤ g, (j:ℝ)/g=(a:ℝ)/q := by
  obtain ⟨hd,hg⟩ := Nat.mem_divisors.mp hq
  have hqp := Nat.pos_of_mem_divisors hq
  have hap : a ≤ q := by have := mem_range.mp (mem_filter.mp ha).1; omega
  refine ⟨a*(g/q), ?_, ?_⟩
  · calc _ ≤ q*(g/q) := Nat.mul_le_mul_right _ hap
         _ = g := Nat.mul_div_cancel' hd
  · apply (div_eq_div_iff (by exact_mod_cast hg) (by exact_mod_cast hqp.ne')).mpr
    exact_mod_cast (show a*(g/q)*q=a*g by rw [mul_assoc,Nat.div_mul_cancel hd])

private theorem twoCenters {a b q r g M : ℕ} {t W : ℝ}
    (hq : 0<q) (hr : 0<r) (hqg : q≤g) (hrM : r≤M)
    (hrW : W ≤ 1/(4*(r:ℝ)*g)) (h₁ : |t-(a:ℝ)/q| ≤ peakR M g)
    (h₂ : |t-(b:ℝ)/r| ≤ W) : a*r=b*q := by
  by_contra h
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hs : 1/(4*(r:ℝ)*g) ≤ 1/(4*(r:ℝ)*q) := by
    apply one_div_le_one_div_of_le (by positivity); gcongr
  have hs' : peakR M g ≤ 1/(4*(r:ℝ)*q) := by
    apply one_div_le_one_div_of_le (by positivity); gcongr <;> assumption_mod_cast
  have ht := abs_sub_le ((a:ℝ)/q) t ((b:ℝ)/r)
  rw [abs_sub_comm ((a:ℝ)/q) t] at ht
  have he : 1/((q:ℝ)*r) = 4*(1/(4*(r:ℝ)*q)) := by field_simp
  have hh := centerSep hq hr h
  rw [he] at hh
  linarith [show 0 < 1/(4*(r:ℝ)*q) by positivity]

private theorem wide_at_peak {a q n M g B H : ℕ} {t : ℝ} (hn : 0<n) (hg : 0<g)
    (hq : q ∈ g.divisors) (ha : a∈numSet q) (hBM : B≤M) (hH : 4*H*g≤n)
    (ht : |t-(a:ℝ)/q|≤peakR M g) :
    t ∈ wide n B H ↔ q≤B ∧ |t-(a:ℝ)/q| ≤ (H:ℝ)/(q*n) := by
  have hqp := Nat.pos_of_mem_divisors hq
  obtain ⟨har,hac⟩ := mem_filter.mp ha
  constructor
  · rintro ⟨r,b,hr,hrB,hbr,hbc,hx⟩
    have hr' : 0<(r:ℝ) := by exact_mod_cast hr
    have hw : (H:ℝ)/(r*n) ≤ 1/(4*(r:ℝ)*g) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hh : 4*(H:ℝ)*g≤n := by exact_mod_cast hH
      nlinarith [mul_le_mul_of_nonneg_left hh hr'.le]
    obtain ⟨rfl,rfl⟩ := centerEq hqp hr hac hbc
      (twoCenters hqp hr (Nat.le_of_dvd hg (Nat.mem_divisors.mp hq).1) (hrB.trans hBM) hw ht hx)
    exact ⟨hrB,hx⟩
  · rintro ⟨hqB,hx⟩
    exact ⟨q,a,hqp,hqB,by have := mem_range.mp har; omega,hac,hx⟩

private theorem mem_peak (n M g B H : ℕ) (hn : 0<n) (hg : 0<g)
    (hBM : B≤M) (hH : 4*H*g≤n) (t : ℝ) :
    t ∈ near M g ∩ (wide n B H)ᶜ ↔
       ∃ q ∈ g.divisors, ∃ a∈numSet q, t ∈ nearCell n M g B H q a := by
  constructor
  · rintro ⟨⟨j,hj,ht⟩,hw⟩
    obtain ⟨q,hq,a,ha,hc⟩ := centerOfGrid j g hg hj
    rw [hc] at ht
    refine ⟨q,hq,a,ha,ht,?_⟩
    have hh := (wide_at_peak hn hg hq ha hBM hH ht).not.mp hw
    simpa only [not_and_or,not_le] using hh
  · rintro ⟨q,hq,a,ha,ht⟩
    obtain ⟨j,hj,hc⟩ := gridOfCenter hq ha
    refine ⟨⟨j,hj,hc.symm ▸ ht.1⟩,?_⟩
    apply (wide_at_peak hn hg hq ha hBM hH ht.1).not.mpr
    simpa only [not_and_or,not_le] using ht.2

private theorem unique_peak {n M g B H q r a b : ℕ} {t : ℝ} (hg : 0<g) (hgM : g≤M)
    (hq : q ∈ g.divisors) (hr : r ∈ g.divisors)
    (ha : a∈numSet q) (hb : b∈numSet r) (hx : t∈ nearCell n M g B H q a)
    (hy : t∈nearCell n M g B H r b) : q=r ∧ a=b := by
  have hrM := (Nat.le_of_dvd hg (Nat.mem_divisors.mp hr).1).trans hgM
  have hrp := Nat.pos_of_mem_divisors hr
  apply centerEq (Nat.pos_of_mem_divisors hq) hrp (mem_filter.mp ha).2 (mem_filter.mp hb).2
  apply twoCenters (Nat.pos_of_mem_divisors hq) hrp (Nat.le_of_dvd hg (Nat.mem_divisors.mp hq).1)
    hrM (W:=peakR M g) _ hx.1 hy.1
  apply one_div_le_one_div_of_le (by positivity); gcongr

theorem peak_indicator (f : ℝ→ℂ) (n M g B H : ℕ) (hn : 0<n) (hg : 0<g) (hgM : g≤M)
    (hBM : B≤M) (hH : 4*H*g≤n) (t : ℝ) :
    (near M g ∩ (wide n B H)ᶜ).indicator f t =
    ∑ q ∈ g.divisors, ∑ a∈numSet q, (nearCell n M g B H q a).indicator f t := by
  classical
  by_cases ht : t ∈ near M g ∩ (wide n B H)ᶜ
  · obtain ⟨q,hq,a,ha,hm⟩ := (mem_peak n M g B H hn hg hBM hH t).mp ht
    rw [Set.indicator_of_mem ht, sum_eq_single_of_mem q hq]
    · rw [sum_eq_single_of_mem a ha,Set.indicator_of_mem hm]
      intro b hb hba
      exact Set.indicator_of_notMem (fun h => hba (unique_peak hg hgM hq hq hb ha h hm).2) _
    · intro r hr hrq
      apply sum_eq_zero
      intro b hb
      exact Set.indicator_of_notMem (fun h => hrq (unique_peak hg hgM hr hq hb ha h hm).1) _
  · rw [Set.indicator_of_notMem ht]
    symm; apply sum_eq_zero; intro q hq; apply sum_eq_zero; intro a ha
    apply Set.indicator_of_notMem; intro h
    exact ht ((mem_peak n M g B H hn hg hBM hH t).mpr ⟨q,hq,a,ha,h⟩)

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

private theorem phase_addC (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast; congr 1; ring

private theorem phase_intC (m : ℤ) : phase m = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I m using 2
  push_cast; ring

private theorem wave_center {q u : ℕ} (hq : 0<q) (hd : q∣u) (l r a : ℕ) (x : ℝ) :
    wave u l r ((a:ℝ)/q+x) = wave u l r x := by
  obtain ⟨k,rfl⟩ := hd
  unfold wave
  apply sum_congr rfl
  intro h _
  rw [mul_add,phase_addC, show ((q*k*h:ℕ):ℝ)*((a:ℝ)/q) = ((k*h*a:ℕ):ℝ) by
    push_cast; field_simp]
  rw [show phase ((k*h*a:ℕ):ℝ)=1 by exact_mod_cast phase_intC ((k*h*a:ℕ):ℤ)]
  simp

private theorem osc_center {q u v : ℕ} (hq : 0<q) (hu : q∣u) (hv : q∣v)
    (n l r k s a : ℕ) (x : ℝ) : osc n u v l r k s ((a:ℝ)/q+x) =
    phase (-(n:ℝ)*((a:ℝ)/q)) * osc n u v l r k s x := by
  unfold osc
  rw [wave_center hq hu,wave_center hq hv,mul_add,phase_addC]
  ring

def peakWindow (n M g B H q : ℕ) : Set ℝ := {x | annulus n M g B H q x}

theorem window_meas (n M g B H q : ℕ) : MeasurableSet (peakWindow n M g B H q) := by
  change MeasurableSet ({x : ℝ | |x|≤peakR M g} ∩ ({_x : ℝ | B < q} ∪ {x : ℝ | (H:ℝ)/(q*n) < |x|}))
  exact (isClosed_le (f:=fun x:ℝ => |x|) (g:=fun _ => peakR M g) continuous_abs continuous_const).measurableSet.inter
    ((MeasurableSet.const (B<q)).union (isOpen_lt (f:=fun _:ℝ => (H:ℝ)/(q*n)) (g:=fun x:ℝ => |x|) continuous_const continuous_abs).measurableSet)

private theorem cell_meas (n M g B H q a : ℕ) : MeasurableSet (nearCell n M g B H q a) := by
  exact (window_meas n M g B H q).preimage (measurable_id.sub measurable_const)

private theorem osc_cont (n u v l r k s : ℕ) : Continuous (osc n u v l r k s) := by
  unfold osc wave phase
  fun_prop

set_option maxHeartbeats 850000 in
theorem peak_integral_cells (n M g B H : ℕ) (hn : 0<n) (hg : 0<g) (hgM : g≤M)
    (hBM : B≤M) (hH : 4*H*g≤n) (f : ℝ→ℂ) (hc : Continuous f) :
    (∫ t in (0:ℝ)..1, (near M g ∩ (wide n B H)ᶜ).indicator f t) =
    ∑ q ∈ g.divisors, ∑ a∈numSet q, ∫ t in (0:ℝ)..1, (nearCell n M g B H q a).indicator f t := by
  have hi (q a : ℕ) : IntervalIntegrable ((nearCell n M g B H q a).indicator f) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hc.integrableOn_Icc.indicator (cell_meas n M g B H q a))
  let F (q a : ℕ) := (nearCell n M g B H q a).indicator f
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ q∈g.divisors, ∑ a∈numSet q,F q a t :=
      intervalIntegral.integral_congr (fun t _ => peak_indicator f n M g B H hn hg hgM hBM hH t)
    _ = ∑ q∈g.divisors, ∫ t in (0:ℝ)..1, ∑ a∈numSet q,F q a t :=
      intervalIntegral.integral_finsetSum (fun q _ => by
        simpa only [F, ← Finset.sum_apply] using IntervalIntegrable.sum (numSet q) (fun a _ => hi q a))
    _ = _ := sum_congr rfl fun q _ => intervalIntegral.integral_finsetSum (fun a _ => hi q a)

theorem centered_cell {q u v : ℕ} (hq : 0<q) (hu : q∣u) (hv : q∣v)
    (n M g B H l r k s a : ℕ) :
    (∫ t in (0:ℝ)..1, (nearCell n M g B H q a).indicator (osc n u v l r k s) t) =
    phase (-(n:ℝ)*((a:ℝ)/q)) * ∫ x in (-(a:ℝ)/q)..(1-(a:ℝ)/q),
      (peakWindow n M g B H q).indicator (osc n u v l r k s) x := by
  let c : ℝ := (a:ℝ)/q
  have ht (t : ℝ) :
      (nearCell n M g B H q a).indicator (osc n u v l r k s) t =
      phase (-(n:ℝ)*c) * (peakWindow n M g B H q).indicator (osc n u v l r k s) (t-c) := by
    by_cases hh : t-c∈peakWindow n M g B H q
    · rw [Set.indicator_of_mem (show t∈nearCell n M g B H q a from hh),Set.indicator_of_mem hh]
      simpa [c] using osc_center hq hu hv n l r k s a (t-c)
    · rw [Set.indicator_of_notMem (show t∉nearCell n M g B H q a from hh),Set.indicator_of_notMem hh,mul_zero]
  simp_rw [ht]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right]
  simp only [c,zero_sub,neg_div]

private theorem support_bounds {f : ℝ→ℂ} {D : Set ℝ} (hm : MeasurableSet D)
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (he : ∀ x∈D, (a≤x ∧ x≤b) ↔ (c≤x ∧ x≤d)) :
    (∫ t in a..b,D.indicator f t) = ∫ t in c..d,D.indicator f t := by
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,setIntegral_indicator hm,
    setIntegral_indicator hm]
  have hset : Set.Icc a b ∩ D = Set.Icc c d ∩ D := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).mp h.1,h.2⟩,fun h => ⟨(he x h.2).mpr h.1,h.2⟩⟩
  rw [hset]

private theorem peakR_le {M g q : ℕ} (hg : 0<g) (hM : 0<M) (hq : q∈g.divisors) :
    peakR M g ≤ 1/(q:ℝ) := by
  apply one_div_le_one_div_of_le (by exact_mod_cast Nat.pos_of_mem_divisors hq)
  have hgq : (q:ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd hg (Nat.mem_divisors.mp hq).1
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  nlinarith [mul_le_mul_of_nonneg_right hM' (show (0:ℝ) ≤ g by positivity)]

private theorem sum_centered {q u v : ℕ} (hu : 0<u) (hv : 0<v)
    (n M B H l r k s : ℕ) (hM : 0<M) (hq : q∈(u.gcd v).divisors) :
    (∑ a∈numSet q, ∫ t in (0:ℝ)..1,
      (nearCell n M (u.gcd v) B H q a).indicator (osc n u v l r k s) t) =
    peakRam n q * ∫ x in (-peakR M (u.gcd v))..(peakR M (u.gcd v)),
      (peakWindow n M (u.gcd v) B H q).indicator (osc n u v l r k s) x := by
  let g := u.gcd v
  let R := peakR M g
  let D := peakWindow n M g B H q
  let f := osc n u v l r k s
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have hq' := Nat.pos_of_mem_divisors hq
  have hqu := (Nat.mem_divisors.mp hq).1.trans (Nat.gcd_dvd_left u v)
  have hqv := (Nat.mem_divisors.mp hq).1.trans (Nat.gcd_dvd_right u v)
  have hm : MeasurableSet D := window_meas ..
  have hr0 : 0≤R := by dsimp [R,peakR]; positivity
  have hrq : R≤1/(q:ℝ) := peakR_le hg hM hq
  have bound (x : ℝ) (hx : x∈D) : -R≤x ∧ x≤R := abs_le.mp hx.1
  simp_rw [centered_cell hq' hqu hqv]
  change (∑ a∈numSet q, phase (-(n:ℝ)*((a:ℝ)/q)) *
    ∫ x in (-(a:ℝ)/q)..(1-(a:ℝ)/q),D.indicator f x) =
    peakRam n q * ∫ x in -R..R,D.indicator f x
  by_cases h1 : q=1
  · subst q
    have hR : R≤1 := by simpa using hrq
    have hzero : (∫ t in (0:ℝ)..1,D.indicator f t) = ∫ t in (0:ℝ)..R,D.indicator f t := by
      apply support_bounds hm (by norm_num) hr0
      intro x hx; have hh := bound x hx; grind
    have hone : (∫ t in (-1:ℝ)..0,D.indicator f t) = ∫ t in -R..0,D.indicator f t := by
      apply support_bounds hm (by norm_num) (by linarith)
      intro x hx; have hh := bound x hx; grind
    have hint (a b : ℝ) (hab : a≤b) : IntervalIntegrable (D.indicator f) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        ((osc_cont n u v l r k s).integrableOn_Icc.indicator hm)
    have hp : phase (-(n:ℝ))=1 := by simpa using phase_intC (-(n:ℤ))
    have hp0 : phase 0 = 1 := by simp [phase]
    have hnum : numSet 1={0,1} := by decide
    have hr1 : peakRam n 1=1 := by simp [peakRam,phase]
    rw [hr1,hnum]
    simp only [Finset.sum_insert (show (0:ℕ) ∉ ({1}:Finset ℕ) by decide),Finset.sum_singleton,
      Nat.cast_one,Nat.cast_zero,div_one,mul_zero,neg_zero,sub_zero,hp0,mul_one,hp,one_mul,
      sub_self,hzero,hone]
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hint _ _ (by linarith)) (hint _ _ hr0)]
  · have har (a : ℕ) (ha : a∈numSet q) : 0<a ∧ a<q := by
      obtain ⟨har,hac⟩ := mem_filter.mp ha
      have har' := mem_range.mp har
      constructor
      · by_contra! hz; have he : a=0 := by omega
        simpa [he,h1] using hac
      · by_contra! h; have he : a=q := by omega
        simpa [he,Nat.Coprime,h1] using hac
    have hnum : numSet q = (range q).filter (fun a=>a.Coprime q) := by
      ext a
      constructor
      · intro h
        exact mem_filter.mpr ⟨mem_range.mpr (har a h).2,(mem_filter.mp h).2⟩
      · intro h
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp (mem_filter.mp h).1;omega),(mem_filter.mp h).2⟩
    rw [peakRam,← hnum,sum_mul]
    apply sum_congr rfl
    intro a ha
    congr 1
    obtain ⟨ha0,haq⟩ := har a ha
    have hqR : (0:ℝ)<q := by exact_mod_cast hq'
    have hlow : R ≤ (a:ℝ)/q := hrq.trans ((div_le_div_iff_of_pos_right hqR).mpr (by exact_mod_cast ha0))
    have hhigh : R ≤ 1-(a:ℝ)/q := by
      apply hrq.trans
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ hqR,one_mul]
      exact_mod_cast (by omega : 1+a≤q)
    simp only [neg_div]
    apply support_bounds hm (by linarith) (by linarith)
    intro x hx
    have hh := bound x hx
    constructor <;> intro _ <;> constructor <;> linarith

theorem common_peak (n M B H u v l r k s : ℕ) (hn : 0<n) (hu : 0<u) (hv : 0<v)
    (huM : u≤M) (hBM : B≤M) (hH : 4*H*(u.gcd v)≤n) :
    (∫ t in (0:ℝ)..1, (near M (u.gcd v) ∩ (wide n B H)ᶜ).indicator (osc n u v l r k s) t) =
    ∑ q∈(u.gcd v).divisors,peakRam n q *
      (∫ x in (-(1:ℝ)/(4*(M:ℝ)*(u.gcd v)))..(1/(4*(M:ℝ)*(u.gcd v))),
       {x : ℝ | annulus n M (u.gcd v) B H q x}.indicator (osc n u v l r k s) x) := by
  have hg := Nat.gcd_pos_of_pos_left v hu
  rw [peak_integral_cells n M (u.gcd v) B H hn hg ((Nat.gcd_le_left v hu).trans huM)
    hBM hH _ (osc_cont ..)]
  apply sum_congr rfl
  intro q hq
  simpa only [peakR,neg_div,peakWindow] using sum_centered hu hv n M B H l r k s (hu.trans_le huM) hq

end
end CornerFour

end

open DyadicMixedB4Geometric (centers sep smoothKernel nearestCenter waveBound commonCenter spacingSum coincidentCount nonneg_smoothKernel cont_smoothKernel integral_smoothKernel integral_smoothKernel_sq distinct_kernel)

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

def pairEnv (a b : ℝ) (u v : ℕ) (z : ℕ×ℕ) (t : ℝ) : ℝ :=
  let x := (z.1:ℝ)/u
  let y := (z.2:ℝ)/v
  if sep u v z=0 then (16/((u:ℝ)*v))*(smoothKernel b x t)^2 else
    (4/((u:ℝ)*v))*(sep u v z)⁻¹*(smoothKernel a x t+smoothKernel a y t)

theorem pair_nonneg (a b : ℝ) (ha : 0≤a) (u v : ℕ) (z : ℕ×ℕ) (t : ℝ) :
    0≤pairEnv a b u v z t := by
  unfold pairEnv;split_ifs
  · positivity
  · exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (abs_nonneg _))) (add_nonneg (nonneg_smoothKernel ha) (nonneg_smoothKernel ha))

theorem pair_cont (a b : ℝ) (ha : 0<a) (hb : 0<b) (u v : ℕ) (z : ℕ×ℕ) :
    Continuous (pairEnv a b u v z) := by
  unfold pairEnv
  split_ifs
  · exact continuous_const.mul ((cont_smoothKernel hb).pow 2)
  · exact continuous_const.mul ((cont_smoothKernel ha).add (cont_smoothKernel ha))

theorem awayPoint (n M u v l r k s : ℕ) (hu : 0<u) (hv : 0<v) (hM : 0<M)
    (hr : r≤n/u) (hs : s≤n/v) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
    (near M (u.gcd v))ᶜ.indicator (fun x=>‖wave u l r x * wave v k s x‖) t ≤
      ∑ z ∈ centers u v, pairEnv (1/((n:ℝ)+1)) (1/(4*(M:ℝ)*(u.gcd v:ℝ))) u v z t := by
  classical
  let a : ℝ := 1/((n:ℝ)+1)
  let b : ℝ := 1/(4*(M:ℝ)*(u.gcd v:ℝ))
  have ha : 0<a := by dsimp [a]; positivity
  have hg : 0<u.gcd v := Nat.gcd_pos_of_pos_left v hu
  have hb : 0<b := by dsimp [b]; positivity
  by_cases hm : t∈(near M (u.gcd v))ᶜ
  · rw [Set.indicator_of_mem hm,norm_mul]
    obtain ⟨i,hi,hi'⟩ := nearestCenter u t ht.1 ht.2
    obtain ⟨j,hj,hj'⟩ := nearestCenter v t ht.1 ht.2
    let x := (i:ℝ)/u
    let y := (j:ℝ)/v
    have hby := mul_le_mul (waveBound (l:=l) hu hr hi') (waveBound (l:=k) hv hs hj') (norm_nonneg _) (mul_nonneg (by positivity) (nonneg_smoothKernel ha.le))
    change _≤(2/(u:ℝ)*smoothKernel a x t)*(2/(v:ℝ)*smoothKernel a y t) at hby
    have hpre : ‖wave u l r t‖*‖wave v k s t‖≤4/((u:ℝ)*v)*(smoothKernel a x t*smoothKernel a y t) := by
      refine hby.trans_eq ?_;ring
    refine le_trans ?_ (single_le_sum (f:=fun z=>pairEnv a b u v z t) (fun z _=>pair_nonneg a b ha.le u v z t) (show (i,j)∈centers u v from mem_product.mpr ⟨hi,hj⟩))
    change _≤pairEnv a b u v (i,j) t
    unfold pairEnv
    by_cases he : x=y
    · have hsep : sep u v (i,j)=0 := by change |x-y|=0;rw [he];simp
      rw [if_pos hsep]
      obtain ⟨h,hh,heh⟩ := commonCenter u v i j hu hv (Nat.le_of_lt_succ (mem_range.mp hi)) he
      have hdist : b < |t-x| := by
        by_contra! hsmall
        apply hm;exact ⟨h,hh,by change |t-(h:ℝ)/(u.gcd v:ℝ)|≤b;rw [←heh];exact hsmall⟩
      have hk : smoothKernel a x t≤2*smoothKernel b x t := by
        unfold smoothKernel
        have hp : 0<a+|t-x| := by positivity
        have hp' : 0<b+|t-x| := by positivity
        rw [mul_one_div]
        apply (div_le_div_iff₀ hp hp').mpr
        linarith
      rw [←he] at hpre
      calc
        _ ≤ _ := hpre
        _ ≤ 4/((u:ℝ)*v)*((2*smoothKernel b x t)*(2*smoothKernel b x t)) :=
          mul_le_mul_of_nonneg_left (mul_self_le_mul_self (nonneg_smoothKernel ha.le) hk) (by positivity)
        _ = _ := by dsimp [x];ring
    · have hsep : sep u v (i,j)≠0 := abs_ne_zero.mpr (sub_ne_zero.mpr he)
      rw [if_neg hsep]
      exact hpre.trans ((mul_le_mul_of_nonneg_left (distinct_kernel ha he) (by positivity : 0≤4/((u:ℝ)*v))).trans_eq (by change _=4/((u:ℝ)*v)*|x-y|⁻¹*_;ring))
  · rw [Set.indicator_of_notMem hm]
    exact sum_nonneg (fun z _=>pair_nonneg a b ha.le u v z t)

end
end CornerFour

end

section

namespace CornerFour
open Finset MeasureTheory
noncomputable section

theorem nearMeasAway (M g : ℕ) : MeasurableSet (near M g) := by
  unfold near
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases h : j≤g
  · simp only [h,true_and]
    exact measurableSet_le (f:= fun t:ℝ => |t-(j:ℝ)/g|) (g:=fun _=>1/(4*(M:ℝ)*g)) (by fun_prop) measurable_const
  · simp [h]

private theorem pair_integral (n : ℕ) (b : ℝ) (hb : 0<b) (u v : ℕ) (hu : 0<u) (hv : 0<v)
    (z : ℕ×ℕ) (hz : z∈centers u v) :
    (∫ t in (0:ℝ)..1,pairEnv (1/((n:ℝ)+1)) b u v z t) ≤
    (32/((u:ℝ)*v*b))*(if sep u v z=0 then 1 else 0)+
      (16*Real.log ((n:ℝ)+2)/((u:ℝ)*v))*(sep u v z)⁻¹ := by
  let a : ℝ := 1/((n:ℝ)+1)
  have ha : 0<a := by dsimp [a]; positivity
  let x := (z.1:ℝ)/u
  let y := (z.2:ℝ)/v
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have hcX : x≤1 := (div_le_one (by exact_mod_cast hu)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))
  have hcY : y≤1 := (div_le_one (by exact_mod_cast hv)).mpr (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj))
  have hlog : (1+a)/a=(n:ℝ)+2 := by dsimp [a];field_simp;ring
  by_cases h : sep u v z=0
  · simp only [pairEnv,h,ite_true,inv_zero,mul_zero,add_zero,mul_one]
    rw [intervalIntegral.integral_const_mul]
    calc
      _ ≤ (16/((u:ℝ)*v))*(2/b) := mul_le_mul_of_nonneg_left (integral_smoothKernel_sq hb (by dsimp [x];positivity) hcX) (by positivity)
      _ = _ := by ring
  · simp only [pairEnv,h,ite_false,mul_zero,zero_add]
    have hi := integral_smoothKernel ha (by dsimp [x];positivity) hcX
    have hj := integral_smoothKernel ha (by dsimp [y];positivity) hcY
    rw [hlog] at hi hj
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((cont_smoothKernel ha).intervalIntegrable _ _)
      ((cont_smoothKernel ha).intervalIntegrable _ _)]
    calc
      _ ≤ (4/((u:ℝ)*v))*(sep u v z)⁻¹*(4*Real.log ((n:ℝ)+2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (inv_nonneg.mpr (abs_nonneg _)))
      _ = _ := by ring

theorem awayBound : ∃ C : ℝ, 0<C ∧ ∀ (n M u v l r k s : ℕ), 1≤u → 1≤v → u≤M → v≤M → M≤n →
    r≤n/u → s≤n/v →
    (∫ t in (0:ℝ)..1, (near M (u.gcd v))ᶜ.indicator (fun x=>‖wave u l r x * wave v k s x‖) t) ≤
      C * ((1+Real.log ((n:ℝ)+2))^2 + (M:ℝ)*(u.gcd v:ℝ)^2/((u:ℝ)*v)) := by
  refine ⟨512,by norm_num,?_⟩
  intro n M u v l r k s hu hv hum hvm hmn hr hs
  let g := u.gcd v
  let a : ℝ := 1/((n:ℝ)+1)
  let b : ℝ := 1/(4*(M:ℝ)*g)
  let W : ℝ := Real.log ((n:ℝ)+2)
  have hm : 0<M := hu.trans hum
  have hg : 0<g := Nat.gcd_pos_of_pos_left v hu
  have ha : 0<a := by dsimp [a];positivity
  have hb : 0<b := by dsimp [b];positivity
  have hw : 0≤W := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hI : IntervalIntegrable ((near M g)ᶜ.indicator (fun x=>‖wave u l r x * wave v k s x‖)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hc : Continuous (fun x=>‖wave u l r x * wave v k s x‖) := by unfold wave phase;fun_prop
    exact (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator (nearMeasAway M g).compl
  have hJ (z : ℕ×ℕ) := (pair_cont a b ha hb u v z).intervalIntegrable (μ:=volume) 0 1
  have hbound := intervalIntegral.integral_mono_on zero_le_one hI (IntervalIntegrable.sum (centers u v) (fun z _ => hJ z))
    (fun t ht => by simpa only [Finset.sum_apply] using awayPoint n M u v l r k s hu hv hm hr hs t ht)
  simp only [Finset.sum_apply] at hbound
  rw [intervalIntegral.integral_finsetSum (fun z _ => hJ z)] at hbound
  have hx := hbound.trans (sum_le_sum (s:=centers u v) (fun z hz => pair_integral n b hb u v hu hv z hz))
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hx
  have hco : 0≤16*W/((u:ℝ)*v) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (coincidentCount u v hu hv) (show 0≤32/((u:ℝ)*v*b) by positivity)
  have h2 := mul_le_mul_of_nonneg_left (spacingSum n u v hu hv (hum.trans hmn) (hvm.trans hmn)) hco
  have hc : (32/((u:ℝ)*v*b))*(4*(u.gcd v:ℝ))=512*((M:ℝ)*g^2/((u:ℝ)*v)) := by
    dsimp [b,g];field_simp;ring
  rw [hc] at h1
  have hd : (16*W/((u:ℝ)*v))*(8*((u:ℝ)*v)*(1+W))=128*W*(1+W) := by field_simp;ring
  change _ ≤ (16*W/((u:ℝ)*v))*(8*((u:ℝ)*v)*(1+W)) at h2
  rw [hd] at h2
  change _ ≤ 512*((1+W)^2+(M:ℝ)*g^2/((u:ℝ)*v))
  have hlin : 128*W*(1+W) ≤ 512*(1+W)^2 := by nlinarith [sq_nonneg W]
  exact hx.trans (by linarith only [h1,h2,hlin])
end
end CornerFour

end

end SixCellUpper
