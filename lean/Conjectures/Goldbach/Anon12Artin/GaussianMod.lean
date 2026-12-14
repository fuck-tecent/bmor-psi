import Conjectures.Goldbach.Anon12Artin.Circle
import Conjectures.Goldbach.Anon12Artin.Densities

namespace Conjectures.Goldbach.Anon12Artin_aux.Ray

open Finset Selberg QuadraticAlgebra

noncomputable section

abbrev Res (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) 0

def reduce (n : ℕ) : GaussianInt →+* Res n where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

variable {m n : ℕ}

lemma reduce_onto (n : ℕ) : Function.Surjective (reduce n) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := ZMod.intCast_surjective x
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective y
  exact ⟨⟨u,v⟩,by change (⟨(u : ZMod n),(v : ZMod n)⟩ : Res n) = _; rw [hu,hv]⟩

lemma res_norm (z : Res n) : z.norm = z.re^2+z.im^2 := by rw [norm_def]; ring

lemma reduce_norm (z : GaussianInt) : (reduce n z).norm = (z.norm : ZMod n) := by
  rw [res_norm,Zsqrtd.norm_def]
  change (z.re : ZMod n)^2 + (z.im : ZMod n)^2 = _
  push_cast
  ring

def crt (h : m.Coprime n) : Res (m*n) ≃+* Res m × Res n where
  toFun z := (⟨(ZMod.chineseRemainder h z.re).1,(ZMod.chineseRemainder h z.im).1⟩,
    ⟨(ZMod.chineseRemainder h z.re).2,(ZMod.chineseRemainder h z.im).2⟩)
  invFun z := ⟨(ZMod.chineseRemainder h).symm (z.1.re,z.2.re),
    (ZMod.chineseRemainder h).symm (z.1.im,z.2.im)⟩
  left_inv z := by simp
  right_inv z := by simp
  map_mul' z w := by ext <;> simp
  map_add' z w := by ext <;> simp

lemma crt_reduce (h : m.Coprime n) (z : GaussianInt) :
    crt h (reduce (m*n) z) = (reduce m z,reduce n z) := by
  ext <;> simp [crt,reduce]

instance resFinite (n : ℕ) [NeZero n] : Finite (Res n) :=
  Finite.of_equiv _ (equivProd (-1 : ZMod n) 0).symm

lemma unit_size (n : ℕ) [NeZero n] : Nat.card (ZMod n)ˣ = n.totient := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]

lemma res_size (n : ℕ) [NeZero n] : Nat.card (Res n) = n^2 := by
  rw [Nat.card_congr (equivProd (-1 : ZMod n) 0),Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,sq]

lemma card_crt (h : m.Coprime n) : Nat.card (Res (m*n))ˣ = Nat.card (Res m)ˣ * Nat.card (Res n)ˣ := by
  rw [Nat.card_congr (Units.mapEquiv (crt h).toMulEquiv).toEquiv,
    Nat.card_congr MulEquiv.prodUnits.toEquiv,Nat.card_prod]

lemma card_prime (hp : n.Prime) (hodd : 2 < n) :
    (Nat.card (Res n)ˣ : ℤ) = ((n : ℤ)-1) * (n-ZMod.χ₄ n) := by
  classical
  have : Fact n.Prime := ⟨hp⟩
  let good (pt : ZMod n × ZMod n) := pt.1^2+pt.2^2 ≠ 0
  let f := fun u : (Res n)ˣ => (u.val.re,u.val.im)
  have hu (z : Res n) : IsUnit z ↔ good (z.re,z.im) := by
    rw [isUnit_iff_norm_isUnit,res_norm,isUnit_iff_ne_zero]
  have he : Nat.card (Res n)ˣ = (univ.filter good).card := by
    let F : (Res n)ˣ → {pt // good pt} := fun u => ⟨f u,(hu u.val).mp u.isUnit⟩
    have hb : Function.Bijective F := by
      constructor
      · exact fun u v h => Units.ext ((equivProd (-1 : ZMod n) 0).injective (congrArg Subtype.val h))
      · rintro ⟨⟨u,v⟩,h⟩
        exact ⟨((hu ⟨u,v⟩).mpr h).unit,rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective F hb),Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hrow (u : ZMod n) : (∑ v : ZMod n, if good (u,v) then (1 : ℤ) else 0) =
      n - (ZMod.χ₄ n + 1) + (if u = 0 then ZMod.χ₄ n else 0) := by
    have hsum : (∑ v : ZMod n, if good (u,v) then (1 : ℤ) else 0) =
        ∑ v : ZMod n, (1 - if u^2+v^2 = 0 then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun v _ => ?_
      simp only [good]
      split_ifs <;> first | contradiction | ring
    rw [hsum,sum_sub_distrib,Circle.row hodd,sub_zero,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    by_cases hz : u = 0
    · simp [hz]; ring
    · rw [quadraticChar_sq_one' hz,ite_eq_right hz]; ring
  rw [he,← sum_boole,Fintype.sum_prod_type]
  refine (sum_congr rfl fun u _ => hrow u).trans ?_
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring

lemma card_prod (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime ∧ 3 < r) :
    (Nat.card (Res (∏ r ∈ S, r))ˣ : ℝ) * (∏ r ∈ S, probability false r) =
      (Nat.totient (∏ r ∈ S, r) : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : Nat.card (Res 1) = 1 := by rw [res_size]; norm_num
    have : Subsingleton (Res 1) := (Nat.card_eq_one_iff_unique.mp hs).1
    have h1 : Nat.card (Res 1)ˣ = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun _ _ => Units.ext (Subsingleton.elim ..)⟩,⟨(1 : (Res 1)ˣ)⟩⟩
    rw [prod_empty,prod_empty,mul_one,Nat.totient_one,h1]
  | @insert p S hp ih =>
    obtain ⟨hprime,hlarge⟩ := hS p (mem_insert_self ..)
    have hs : ∀ r ∈ S, r.Prime ∧ 3 < r := fun r hr => hS r (mem_insert_of_mem hr)
    have hcop : p.Coprime (∏ r ∈ S, r) := Nat.Coprime.prod_right (fun r hr =>
      (Nat.coprime_primes hprime (hs r hr).1).mpr (by rintro rfl; contradiction))
    have hcount : (Nat.card (Res p)ˣ : ℝ) * probability false p = p.totient := by
      have he : (Nat.card (Res p)ˣ : ℝ) = ((p : ℝ)-1) * (p-ZMod.χ₄ p) := by
        exact_mod_cast card_prime hprime (by omega)
      have hpos : (ZMod.χ₄ p : ℝ) < p := (chi_bounds p).2.trans_lt (by exact_mod_cast hprime.one_lt)
      rw [he,Nat.totient_prime hprime,Nat.cast_sub hprime.one_le]
      simp only [probability,Bool.false_eq_true,ite_false,Nat.cast_one]
      field_simp
    rw [prod_insert hp,prod_insert hp,card_crt hcop,Nat.totient_mul hcop,Nat.cast_mul,Nat.cast_mul,
      ← hcount,← ih hs]
    ring

lemma card_mass (hd : Squarefree n) (hr : ∀ r ∈ n.primeFactors, 3 < r) :
    (Nat.card (Res n)ˣ : ℝ) * localMass (probability false) n = n.totient := by
  have hh := card_prod n.primeFactors (fun r h => ⟨Nat.prime_of_mem_primeFactors h,hr r h⟩)
  rw [Nat.prod_primeFactors_of_squarefree hd] at hh
  exact hh

end

end Conjectures.Goldbach.Anon12Artin_aux.Ray
