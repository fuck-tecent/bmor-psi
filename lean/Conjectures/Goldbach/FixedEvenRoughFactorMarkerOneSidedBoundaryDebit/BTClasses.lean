import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BTBrun
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.JBPrimeBV
open Finset Filter Real ChenCore
open scoped Classical
noncomputable section
namespace Boundary
variable {N d p l r q c : ℕ} {S U : Finset ℕ}

def modulus (U : Finset ℕ) := ∏ p ∈ U, p
def g (p : ℕ) := 1 / ((p:ℝ)-1)
def primes (l r : ℕ) := (Ioc l r).filter Nat.Prime
def hit (N d n p : ℕ) := p ∣ N-d*n

lemma inv_class (hq : 0 < q) (hd : d.Coprime q) (hn : N.Coprime q) :
    ∃ c : ℕ, c < q ∧ c.Coprime q ∧ d*c ≡ N [MOD q] := by
  let a := Nat.chineseRemainder hd 0 N
  obtain ⟨z,hz⟩ := Nat.modEq_zero_iff_dvd.mp a.prop.1
  have hz' : d*z ≡ N [MOD q] := hz ▸ a.prop.2
  have he := ((Nat.mod_modEq z q).mul_left d).trans hz'
  refine ⟨z % q,Nat.mod_lt z hq,?_,he⟩
  exact (Nat.coprime_mul_iff_left.mp (show (d*(z % q)).Coprime q from he.gcd_eq.trans hn)).2

lemma mod_pos (h : ∀ p ∈ U, Nat.Prime p) : 0 < modulus U :=
  prod_pos (fun p hp => (h p hp).pos)

lemma tot (h : ∀ p ∈ U, Nat.Prime p) : dep g U = ((modulus U).totient:ℝ)⁻¹ := by
  induction U using Finset.induction_on with
  | empty => simp [modulus,dep]
  | @insert p U hp ih =>
    have hp' := h p (mem_insert_self ..)
    have hU : ∀ q ∈ U, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    have hc : p.Coprime (modulus U) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp' (hU q hq)).mpr (by rintro rfl;contradiction)
    rw [show dep g (insert p U) = g p * dep g U from prod_insert hp,
      show modulus (insert p U) = p * modulus U from prod_insert hp, ih hU,
      Nat.totient_mul hc,Nat.totient_prime hp',Nat.cast_mul,Nat.cast_sub hp'.one_le,
      Nat.cast_one,mul_inv,g,one_div]

lemma all_hits {n : ℕ} (hn : d*n < N) (hU : ∀ p ∈ U, Nat.Prime p) :
    (∀ p ∈ U, hit N d n p) ↔ d*n ≡ N [MOD modulus U] := by
  rw [Nat.modEq_iff_dvd' hn.le]
  constructor
  · intro hh
    have hu : U ⊆ (N-d*n).primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨hU p hp,hh p hp,(Nat.sub_pos_of_lt hn).ne'⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hu).trans (Nat.prod_primeFactors_dvd _)
  · exact fun he p hp => (dvd_prod_of_mem (fun i => i) hp).trans he

def capset (l r q c : ℕ) := (Ioc l r).filter fun p => p.Prime ∧ p % q = c

lemma count_class (hl : l ≤ r) (q c : ℕ) :
    ((capset l r q c).card:ℝ) = (primeAPCount r q c:ℝ) - primeAPCount l q c := by
  let P := fun n : ℕ => n.Prime ∧ n % q = c
  have h : (Icc 1 r).filter P = (Icc 1 l).filter P ∪ capset l r q c := by
    ext n
    simp only [P,mem_filter,mem_Icc,capset,mem_Ioc,mem_union]
    grind
  have hd : Disjoint ((Icc 1 l).filter P) (capset l r q c) :=
    disjoint_left.mpr fun n hn ht => (not_lt.mpr (mem_Icc.mp (mem_filter.mp hn).1).2)
      (mem_Ioc.mp (mem_filter.mp ht).1).1
  rw [eq_sub_iff_add_eq,add_comm]
  unfold primeAPCount
  rw [Nat.floor_natCast,Nat.floor_natCast]
  exact_mod_cast (card_union_of_disjoint hd).symm.trans (congrArg Finset.card h.symm)

def M (l r : ℕ) := li2 r - li2 l
def fee (r : ℕ) (U : Finset ℕ) := 2 * maxPrimeAPError r (modulus U)

lemma class_error (hl : l ≤ r) (hr : d*r < N) (hU : ∀ p ∈ U, Nat.Prime p)
    (hd : ∀ p ∈ U, ¬ p ∣ d) (hn : ∀ p ∈ U, ¬ p ∣ N) :
    |((layer (primes l r) (hit N d) U ∅).card:ℝ) - M l r * dep g U| ≤ fee r U := by
  have hd' : d.Coprime (modulus U) := Nat.Coprime.prod_right fun p hp =>
    ((hU p hp).coprime_iff_not_dvd.mpr (hd p hp)).symm
  have hn' : N.Coprime (modulus U) := Nat.Coprime.prod_right fun p hp =>
    ((hU p hp).coprime_iff_not_dvd.mpr (hn p hp)).symm
  obtain ⟨c,hc,hcop,he⟩ := inv_class (mod_pos hU) hd' hn'
  have h : layer (primes l r) (hit N d) U ∅ = capset l r (modulus U) c := by
    ext n
    by_cases hI : n ∈ Ioc l r
    · have hv := (Nat.mul_le_mul_left d (mem_Ioc.mp hI).2).trans_lt hr
      have hm : d*n ≡ N [MOD modulus U] ↔ n % modulus U = c := by
        rw [← Nat.mod_eq_of_lt hc] 
        change d*n ≡ N [MOD modulus U] ↔ n ≡ c [MOD modulus U]
        exact ⟨fun ht => (ht.trans he.symm).cancel_left_of_coprime hd'.symm,
          fun ht => (ht.mul_left d).trans he⟩
      simp [layer,primes,capset,hI,all_hits hv hU,hm]
    · simp [layer,primes,capset,hI]
  rw [h,count_class hl,tot hU,M,sub_mul,← div_eq_mul_inv,← div_eq_mul_inv,fee]
  have h₁ := PrimeBV.abs_primeAPCount_sub_li2_le_max (Nat.cast_nonneg r) le_rfl hc hcop
  have h₂ := PrimeBV.abs_primeAPCount_sub_li2_le_max (Nat.cast_nonneg l) (Nat.cast_le.mpr hl) hc hcop
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

end Boundary
end
