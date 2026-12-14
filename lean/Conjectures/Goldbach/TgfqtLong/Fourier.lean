import Conjectures.Goldbach.TgfqtLong.DivisorSums
import Conjectures.Goldbach.TgfqtLong.Stepanov

/-!
# Fourier comparison and the dual moment equations

Telescope the averages in the dimension of the short box. A nonzero frequency
on the last coefficient controls each successive difference. Separate the deleted
residues, then use quadratic Gauss sums to express the remaining sum on an affine
moment fiber. Empty fibers and the range of full column rank are treated directly.
-/

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler

variable {ι : Type} [Fintype ι] {m n : ℕ}

def tracePow (z : ι → ℂ) (r : ℕ) : ℂ := ∑ i, z i ^ r

def signed (z : ι → ℂ) (r : ℕ) : ℂ := (-1)^r * (univ.val.map z).esymm r

def relates (A B : ℕ → ℂ) : Prop :=
  ∀ n, 0 < n → n * A n = ∑ j ∈ Icc 1 n, A (n-j) * B j

theorem reciprocal (A : ℕ → ℂ) (h0 : A 0 = 1) (hd : ∀ n, m < n → A n = 0) :
    ∃ z : Fin m → ℂ, ∀ n, A n = signed z n := by
  let F : ℂ[X] := ∑ j ∈ range (m+1), C (A (m-j)) * X^j
  have hc (n : ℕ) (h : n ≤ m) : F.coeff n = A (m-n) := by
    unfold F
    rw [finsetSum_coeff,sum_eq_single_of_mem n (mem_range.mpr (by omega))]
    · simp
    · intro j _ hj
      simp [coeff_X_pow,hj.symm]
  have hl : F.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    exact fun j hj => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  have h1 : F.coeff m = 1 := by rw [hc m le_rfl,Nat.sub_self,h0]
  have hh := natDegree_eq_of_le_of_coeff_ne_zero hl (h1 ▸ one_ne_zero)
  have hm := monic_of_natDegree_le_of_coeff_eq_one m hl h1
  have hs := IsAlgClosed.splits F
  have he (n : ℕ) : A n = (-1:ℂ)^n * F.roots.esymm n := by
    rcases le_or_gt n m with h|h
    · have h' := coeff_eq_esymm_roots_of_splits hs (k:=m-n) (by omega)
      rwa [hm.leadingCoeff, one_mul, hh, Nat.sub_sub_self h, hc _ (by omega),Nat.sub_sub_self h] at h'
    · rw [hd n h, Multiset.esymm_of_card_lt (by rw [← hs.natDegree_eq_card_roots,hh];exact h),mul_zero]
  have hen (R : Multiset ℂ) (q : R.card = m) : ∃ z : Fin m → ℂ, univ.val.map z = R := by
    rw [← q,← Multiset.length_toList]
    refine ⟨R.toList.get,?_⟩
    rw [val_univ_fin,Multiset.map_coe,List.map_get_finRange,Multiset.coe_toList]
  obtain ⟨z,hz⟩ := hen F.roots (hs.natDegree_eq_card_roots.symm.trans hh)
  exact ⟨z,fun n => by rw [signed,hz];exact he n⟩

theorem newton (z : ι → ℂ) : relates (signed z) (fun n => -tracePow z n) := by
  intro n _
  have he := congrArg (MvPolynomial.aeval z : MvPolynomial ι ℂ →ₐ[ℂ] ℂ)
    (MvPolynomial.mul_esymm_eq_sum ι ℂ n)
  simp only [map_mul, map_natCast,map_pow,map_neg,map_one,map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm,MvPolynomial.psum,MvPolynomial.aeval_X] at he
  change (n:ℂ) * ((-1:ℂ)^n * (univ.val.map z).esymm n) = _
  rw [mul_left_comm,he,← mul_assoc,← pow_add,show n+(n+1) = 2*n+1 by omega,
    pow_succ,pow_mul,neg_one_sq,one_pow,one_mul,neg_one_mul,← sum_neg_distrib]
  symm
  apply sum_bij (fun j _ => (n-j,j))
  · intro j hj
    obtain ⟨_,_⟩ := mem_Icc.mp hj
    rw [mem_filter,HasAntidiagonal.mem_antidiagonal]
    exact ⟨by dsimp;omega,by dsimp;omega⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h
  · rintro ⟨i,j⟩ hij
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at hij
    dsimp only at hij
    exact ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,Prod.ext (by dsimp;omega) rfl⟩
  · intro j hj
    simp only [tracePow,signed,mul_neg]

theorem uniq {A B C : ℕ → ℂ} (ha : A 0 = 1) (hb : relates A B) (hc : relates A C)
    (n : ℕ) (hn : 0 < n) : B n = C n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := (hb n hn).symm.trans (hc n hn)
    have he (j) (hj : j ∈ (Icc 1 n).erase n) : A (n-j)*B j = A (n-j)*C j := by
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      obtain ⟨hl,ht⟩ := mem_Icc.mp hj
      rw [ih j (by omega) hl]
    have hm : n ∈ Icc 1 n := mem_Icc.mpr ⟨hn,le_rfl⟩
    rw [← add_sum_erase _ _ hm,← add_sum_erase (Icc 1 n) (fun j => A (n-j) * C j) hm,
      sum_congr rfl he,Nat.sub_self,ha,one_mul,one_mul] at h
    exact add_right_cancel h

theorem spectrum {A B : ℕ → ℂ} (ha : A 0 = 1) (hd : ∀ n, m < n → A n = 0)
    (hb : relates A B) :
    ∃ z : Fin m → ℂ, (∀ n, A n = signed z n) ∧ ∀ n, 0 < n → B n = -tracePow z n := by
  obtain ⟨z,hz⟩ := reciprocal A ha hd
  exact ⟨z,hz,uniq ha hb (by rw [funext hz]; exact newton z)⟩

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def twist (D f : K[X]) : ℂ := (quadraticChar K (f.resultant D) : ℂ)

def coeffA (D : K[X]) (n : ℕ) : ℂ := ∑ f ∈ mon n, twist D f

def coeffB (D : K[X]) (n : ℕ) : ℂ := ∑ f ∈ mon n, (Λ f:ℂ) * twist D f

variable {D f g : K[X]} {n j : ℕ}

theorem twist_one (D : K[X]) : twist D 1 = 1 := by
  simp [twist]

theorem twist_mul (D : K[X]) (hf : f.Monic) (hg : g.Monic) :
    twist D (f*g) = twist D f * twist D g := by
  rw [twist, natDegree_mul hf.ne_zero hg.ne_zero, resultant_mul_left _ _ _ _ le_rfl,
    map_mul,Int.cast_mul]
  rfl

theorem twist_pow (D : K[X]) (hf : f.Monic) (j : ℕ) :
    twist D (f^j) = twist D f ^ j := by
  unfold twist
  rw [resultant_pow_left _ _ _ _ (by simp [hf.leadingCoeff]) le_rfl,map_pow,Int.cast_pow]

theorem coeffA_zero (D : K[X]) : coeffA D 0 = 1 := by
  have hh : mon (F:=K) 0 = {1} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_mon];simp)
    exact singleton_subset_iff.mpr (mem_mon_iff.mpr ⟨monic_one,natDegree_one⟩)
  rw [coeffA,hh,sum_singleton,twist_one]

theorem sel_sum (D f : K[X]) (j : ℕ) :
    ((∑ g ∈ sel (mon j) (fun g => g ∣ f), Λ g):ℂ) * twist D f =
      ∑ g ∈ mon j, if g ∣ f then (Λ g:ℂ) * twist D f else 0 := by
  rw [← sum_filter,sum_mul]
  have he : sel (mon j) (fun g => g ∣ f) = (mon j).filter (fun g => g ∣ f) := by
    ext x
    rw [mem_sel,mem_filter]
  rw [he]

theorem weight_by_degree (D : K[X]) (hf : f ∈ mon n) :
    n * twist D f = ∑ j ∈ Icc 1 n, ∑ g ∈ mon j, if g ∣ f then (Λ g:ℂ) * twist D f else 0 := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hf
  have hh := sum_lambda_monic_divisors hm
  rw [hd] at hh
  simp_rw [← sel_sum,← sum_mul,← Complex.ofReal_sum,hh,Complex.ofReal_natCast]

theorem fixed_factor (D : K[X]) (hg : g ∈ mon j) (hj : j ≤ n) :
    (∑ f ∈ mon n, if g ∣ f then (Λ g:ℂ) * twist D f else 0) =
      coeffA D (n-j) * ((Λ g:ℂ)*twist D g) := by
  obtain ⟨gm,gd⟩ := mem_mon_iff.mp hg
  rw [← sum_filter,coeffA,sum_mul]
  symm
  apply sum_bij (fun r _ => g*r)
  · intro r hr
    obtain ⟨rm,rd⟩ := mem_mon_iff.mp hr
    apply mem_filter.mpr
    exact ⟨mem_mon_iff.mpr ⟨gm.mul rm, by rw [natDegree_mul gm.ne_zero rm.ne_zero,gd,rd,
      Nat.add_sub_of_le hj]⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => mul_left_cancel₀ gm.ne_zero h
  · intro f hf
    obtain ⟨hm,r,rfl⟩ := mem_filter.mp hf
    obtain ⟨hf,hd⟩ := mem_mon_iff.mp hm
    have hr := gm.of_mul_monic_left hf
    rw [natDegree_mul gm.ne_zero hr.ne_zero, gd] at hd
    exact ⟨r,mem_mon_iff.mpr ⟨hr,by omega⟩,rfl⟩
  · intro r hr
    rw [twist_mul D gm (mem_mon_iff.mp hr).1]
    ring

theorem log_relation (D : K[X]) : relates (coeffA D) (coeffB D) := by
  intro n _
  rw [coeffA,mul_sum,sum_congr rfl (fun f hf => weight_by_degree D hf),sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm,coeffB,mul_sum]
  exact sum_congr rfl fun g hg => fixed_factor D hg (mem_Icc.mp hj).2

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open IntermediateField
open scoped IntermediateField
variable {L : Type} [Field L] [Fintype L] [Algebra K L] [Module.Finite K L]

def orbit (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] (x : L) : K[X] :=
  minpoly K x ^ Module.finrank K⟮x⟯ L

omit [Fintype K] [Fintype L] [DecidableEq K] in
theorem tower (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] [Module.Finite K L]
    (x : L) :
    (minpoly K x).natDegree * Module.finrank K⟮x⟯ L = Module.finrank K L := by
  rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral x : IsIntegral K x),
    Module.finrank_mul_finrank]

theorem orbit_mem (x : L) : orbit K x ∈ mon (Module.finrank K L) :=
  mem_mon_iff.mpr ⟨(minpoly.monic (Algebra.IsIntegral.isIntegral x)).pow _,by
    rw [orbit,natDegree_pow,Nat.mul_comm,tower]⟩

omit [DecidableEq K] in
theorem split_dvd {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    (hd : P.natDegree ∣ Module.finrank K L) : (P.map (algebraMap K L)).Splits := by
  have h := (map_dvd_map (algebraMap K L) (algebraMap K L).injective hm).mpr
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd)
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    ← Module.natCard_eq_pow_finrank] at h
  have hr : 1 < Nat.card L := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  exact splits_X_pow_nat_card_sub_X.of_dvd (X_pow_sub_X_ne_zero hr) h

omit [DecidableEq K] [Fintype K] in
theorem orbit_pow {P : K[X]} {j : ℕ} (hm : P.Monic) (hi : Irreducible P)
    (hd : P.natDegree * j = Module.finrank K L) (x : L) :
    orbit K x = P^j ↔ x ∈ P.rootSet L := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral _
  have he : orbit K x = P^j ↔ minpoly K x = P := by
    constructor
    · intro h
      have h' : 0 < Module.finrank K⟮x⟯ L := Module.finrank_pos
      exact monic_eq_of_irreducible_dvd_pow hm hi (minpoly.monic hx) (minpoly.irreducible hx)
        (by rw [← h]; exact dvd_pow_self _ h'.ne')
    · intro h
      have hu := tower K x
      rw [h,← hd] at hu
      have hh := Nat.eq_of_mul_eq_mul_left (irreducible_natDegree_pos hi) hu
      rw [orbit,h,hh]
  rw [he,mem_rootSet]
  constructor
  · intro h
    exact ⟨hm.ne_zero,by rw [← h]; exact minpoly.aeval _ _⟩
  · intro h
    exact (minpoly.eq_of_irreducible_of_monic hi h.2 hm).symm

theorem orbit_count {f : K[X]} (hf : f ∈ mon (Module.finrank K L)) :
    ((univ.filter (fun x : L => orbit K x = f)).card:ℝ) = Λ f := by
  by_cases h : ∃ P : K[X], P.Monic ∧ Irreducible P ∧ ∃ j, 1 ≤ j ∧ f = P ^ j
  · obtain ⟨P,hm,hi,j,hj,rfl⟩ := h
    have hd := (mem_mon_iff.mp hf).2
    rw [natDegree_pow,Nat.mul_comm] at hd
    have he : (↑(univ.filter (fun x : L => orbit K x = P^j)):Set L) = P.rootSet L := by
      ext x
      simp only [mem_coe,mem_filter,mem_univ,true_and,orbit_pow hm hi hd]
    rw [lambda_pow hm hi hj,← Set.ncard_coe_finset,he, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi)
        (split_dvd hm hi ⟨j,hd.symm⟩)]
  · rw [lambda_eq_zero_of_not_prime_pow h]
    have he : (univ.filter (fun x : L => orbit K x = f)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hi : IsIntegral K x := Algebra.IsIntegral.isIntegral _
      exact h ⟨_,minpoly.monic hi,minpoly.irreducible hi,_,Module.finrank_pos,
        (mem_filter.mp hx).2.symm⟩
    rw [he,card_empty,Nat.cast_zero]

omit [DecidableEq K] in
theorem orbit_norm (x : L) (D : K[X]) :
    (orbit K x).resultant D = Algebra.norm K (aeval x D) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  let b := adjoin.powerBasis hx
  let e := (K⟮x⟯).val
  have hgen : e b.gen = x := rfl
  have hmin : minpoly K x = minpoly K b.gen := by
    simpa only [hgen] using minpoly.algHom_eq e e.injective b.gen
  have he : aeval x D = algebraMap K⟮x⟯ L (aeval b.gen D) := by
    change aeval x D = e (aeval b.gen D)
    simpa only [hgen] using aeval_algHom_apply e b.gen D
  rw [orbit,resultant_pow_left _ _ _ _ (by simp [(minpoly.monic hx).leadingCoeff]) le_rfl,hmin,
    FqtPellet.resultant_norm b,he,← Algebra.norm_norm (A:=L) (S:=K⟮x⟯),Algebra.norm_algebraMap,
    map_pow]

theorem orbit_sum [DecidableEq L] (ho : Odd (Fintype.card K)) (D : K[X]) :
    coeffB D (Module.finrank K L) = ∑ x : L, (quadraticChar L (aeval x D):ℂ) := by
  have hh (x : L) : twist D (orbit K x) = (quadraticChar L (aeval x D):ℂ) := by
    rw [twist,orbit_norm,FqtPellet.norm_character ho]
  rw [coeffB,← sum_fiberwise_of_maps_to (s:=univ) (fun x _ => orbit_mem (K:=K) (L:=L) x)
    (fun x : L => (quadraticChar L (aeval x D):ℂ))]
  refine sum_congr rfl fun f hf => ?_
  have he (x : L) (hx : x ∈ univ.filter (fun x : L => orbit K x = f)) :
      (quadraticChar L (aeval x D):ℂ) = twist D f := by rw [← hh,(mem_filter.mp hx).2]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← orbit_count hf, Complex.ofReal_natCast]

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler

variable {ι : Type} [Fintype ι] {m d : ℕ} {x C : ℝ} {z : ι → ℂ}

theorem remove (hb : ∀ n, 0 < n → ‖tracePow z n‖ ≤ C) (T : Finset ℂ) :
    ∃ D : ℝ, ∀ n, 0 < n → ‖∑ i, z i ^ n * ∏ v ∈ T, (z i-v)‖ ≤ D := by
  induction T using Finset.induction_on with
  | empty => exact ⟨C,by simpa [tracePow] using hb⟩
  | @insert v T hv ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D + ‖v‖*D,?_⟩
    intro n hn
    let f (i) := ∏ w ∈ T, (z i-w)
    have he (i) : z i ^ n * ∏ w ∈ insert v T, (z i-w) =
        z i ^ (n+1) * f i - v * (z i^n * f i) := by
      rw [prod_insert hv,pow_succ]
      unfold f
      ring
    rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,← mul_sum]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add (hD _ (by omega)) (mul_le_mul_of_nonneg_left (hD _ hn) (norm_nonneg _))

theorem isolate (hb : ∀ n, 0 < n → ‖tracePow z n‖ ≤ C) (i : ι) : ‖z i‖ ≤ 1 := by
  let T := (univ.image z).erase (z i)
  let D := ∏ v ∈ T, (z i - v)
  let S := univ.filter (fun j => z j = z i)
  have hS : 0 < S.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,rfl⟩⟩
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun v h =>
    sub_ne_zero.mpr (mem_erase.mp h).1.symm
  obtain ⟨B,hB⟩ := remove hb T
  have ht (n : ℕ) (j : ι) : z j ^ n * ∏ v ∈ T, (z j-v) =
      if z j = z i then z i ^ n * D else 0 := by
    by_cases h : z j = z i
    · rw [h,ite_eq_left rfl]
    · have hj : z j ∈ T := mem_erase.mpr ⟨h,mem_image_of_mem z (mem_univ j)⟩
      rw [ite_eq_right h,prod_eq_zero hj (sub_self _),mul_zero]
  have hp : 0 < (S.card : ℝ)*‖D‖ := mul_pos (Nat.cast_pos.mpr hS) (norm_pos_iff.mpr hD)
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B / ((S.card:ℝ)*‖D‖)) h
  have he := hB (n+1) (by omega)
  rw [sum_congr rfl (fun j _ => ht _ j), ← sum_filter, sum_const, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast,norm_mul,norm_pow] at he
  have hlt := (div_lt_iff₀ hp).mp (hn.trans_le (pow_le_pow_right₀ h.le (Nat.le_succ _)))
  change (S.card:ℝ) * (‖z i‖^(n+1) * ‖D‖) ≤ B at he
  exact hlt.not_ge (by rw [mul_left_comm];exact he)

theorem descend (hd : 0 < d) (hx : 0 < x) (hb : ∀ n, 0 < n →
    ‖tracePow z (d*n)‖ ≤ C * x^(d*n)) (i : ι) : ‖z i‖ ≤ x := by
  let w (i : ι) := (z i / (x:ℂ)) ^ d
  have hw (n) (hn : 0 < n) : ‖tracePow w n‖ ≤ C := by
    simp only [tracePow,w,← pow_mul,div_pow,← sum_div,norm_div,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hx]
    exact (div_le_iff₀ (by positivity)).mpr (hb n hn)
  have h := isolate hw i
  unfold w at h
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx] at h
  apply (div_le_one hx).mp
  exact (pow_le_pow_iff_left₀ (by positivity) zero_le_one hd.ne').mp (by simpa using h)

theorem signed_bound (hz : ∀ i, ‖z i‖ ≤ x) (n : ℕ) :
    ‖signed z n‖ ≤ (Nat.choose (Fintype.card ι) n : ℝ) * x^n := by
  rw [signed,esymm_map_val,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply (norm_sum_le _ _).trans
  have hb (s) (hs : s ∈ powersetCard n (univ:Finset ι)) :
      ‖∏ i ∈ s, z i‖ ≤ x^n := by
    rw [norm_prod]
    have hc := (mem_powersetCard.mp hs).2
    exact (prod_le_prod₀ (g:=fun _ => x) (fun _ _ => norm_nonneg _) (fun i _ => hz i)).trans_eq
      (by rw [prod_const,hc])
  exact (sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ])

theorem l_bound {A B : ℕ → ℂ} (ha : A 0 = 1) (ht : ∀ n, m < n → A n = 0)
    (hr : relates A B) (hd : 0 < d) (hx : 0 < x)
    (hb : ∀ n, 0 < n → ‖B (d*n)‖ ≤ C * x^(d*n)) (n : ℕ) :
    ‖A n‖ ≤ (Nat.choose m n : ℝ) * x^n := by
  obtain ⟨z,hz,hb'⟩ := spectrum ha ht hr
  have hw (k) (hk : 0 < k) : ‖tracePow z (d*k)‖ ≤ C * x^(d*k) := by
    simpa only [hb' _ (Nat.mul_pos hd hk),norm_neg] using hb k hk
  rw [hz]
  simpa only [Fintype.card_fin] using signed_bound (descend hd hx hw) n

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open IntermediateField
open scoped IntermediateField
variable {L : Type} [Field L] [Fintype L] [Algebra K L] [Module.Finite K L]

variable {D : K[X]}

omit [Fintype K] [Fintype L] [DecidableEq K] [Module.Finite K L] in
theorem linearize [DecidableEq L] (hm : D.Monic) (hs : D.Separable)
    (h : (D.map (algebraMap K L)).Splits) :
    ∃ U : Finset L, U.card = D.natDegree ∧ ∀ x : L, aeval x D = ∏ y ∈ U, (x-y) := by
  let P := D.map (algebraMap K L)
  have hn : P.roots.Nodup := nodup_roots hs.map
  refine ⟨P.roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup hn,← h.natDegree_eq_card_roots,natDegree_map]
  intro x
  rw [aeval_def,← eval_map, h.eval_eq_prod_roots,(hm.map _).leadingCoeff,one_mul,
    Finset.prod,Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]

omit [Fintype K] [DecidableEq K] [Fintype L] [Module.Finite K L] in
theorem split_up [Finite L] (h : Module.finrank K D.SplittingField ∣ Module.finrank K L) :
    (D.map (algebraMap K L)).Splits := by
  obtain ⟨e⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h
  have hs := (SplittingField.splits D).map e.toRingHom
  have he : e.toRingHom.comp (algebraMap K D.SplittingField) = algebraMap K L :=
    e.comp_algebraMap
  rw [Polynomial.map_map, he] at hs
  exact hs

theorem prime_bound (ho : Odd (Fintype.card K)) (hm : D.Monic) (hs : D.Separable)
    (hd : 0 < D.natDegree) (h : Module.finrank K D.SplittingField ∣ Module.finrank K L) :
    ‖coeffB D (Module.finrank K L)‖ ≤
      (16*D.natDegree:ℝ) * (Real.sqrt (Fintype.card K))^(Module.finrank K L) := by
  have hcard := Module.card_eq_pow_finrank (K:=K) (V:=L)
  have hq : Odd (Fintype.card L) := hcard.symm ▸ ho.pow
  have hsq : (Real.sqrt (Fintype.card K))^(Module.finrank K L) = Real.sqrt (Fintype.card L) := by
    rw [hcard,Nat.cast_pow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm]
  obtain ⟨U,hU,he⟩ := linearize hm hs (split_up h)
  have hn : U.Nonempty := card_pos.mp (by omega)
  rw [orbit_sum (L:=L) ho,hsq,← hU]
  simp_rw [he]
  rw [← Int.cast_sum, ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs, Int.cast_sum]
  exact Stepanov.FiniteField.abs_sum_quadraticChar_prod_sub_le (charNotTwo hq) hn

theorem extension_bound (ho : Odd (Fintype.card K)) (hm : D.Monic) (hs : D.Separable)
    (hd : 0 < D.natDegree) {n : ℕ} (hn : 0 < n) (h : Module.finrank K D.SplittingField ∣ n) :
    ‖coeffB D n‖ ≤ (16*D.natDegree:ℝ) * (Real.sqrt (Fintype.card K))^n := by
  let p := ringChar K
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime K _⟩
  let : NeZero n := ⟨hn.ne'⟩
  let L := FiniteField.Extension K p n
  let : Fintype L := Fintype.ofFinite _
  have hf : Module.finrank K L = n := FiniteField.finrank_extension K p n
  rw [← hf] at h ⊢
  exact prime_bound ho hm hs hd h

theorem principal_bound (ho : Odd (Fintype.card K)) (hm : D.Monic) (hs : D.Separable)
    (hd : 0 < D.natDegree) {m : ℕ} (hh : ∀ n, m < n → coeffA D n = 0) (n : ℕ) :
    ‖coeffA D n‖ ≤ (Nat.choose m n:ℝ) * (Real.sqrt (Fintype.card K))^n := by
  have hp : 0 < Module.finrank K D.SplittingField := Module.finrank_pos
  exact l_bound (coeffA_zero D) hh (log_relation D) hp (by positivity)
    (fun i hi => extension_bound ho hm hs hd (Nat.mul_pos hp hi) (dvd_mul_right _ _)) n

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Shift
variable {S : Finset K[X]} {n : ℕ} {P f : K[X]}

def symbol (S : Finset K[X]) (f : K[X]) : ℝ := ∏ P ∈ S, (FqtPellet.eta P f:ℝ)

omit [DecidableEq K] in
theorem prod_props (hs : nice S) (he : S.Nonempty) :
    (full S).Monic ∧ (full S).Separable ∧ (full S).natDegree = wt S ∧ 0 < wt S := by
  refine ⟨monic_prod_of_monic _ _ (fun P hp => (hs P hp).1), ?_,
    natDegree_prod_of_monic _ _ (fun P hp => (hs P hp).1), ?_⟩
  · apply PerfectField.separable_iff_squarefree.mpr
    refine squarefree_prod_of_pairwise_isCoprime ?_ (fun P hp => (hs P hp).2.squarefree)
    intro P hp Q hq hne
    apply (hs P hp).2.isRelPrime_iff_not_dvd.mpr
    exact fun h => hne (eq_of_monic_of_associated (hs P hp).1 (hs Q hq).1
      (Irreducible.associated_of_dvd (hs P hp).2 (hs Q hq).2 h))
  · obtain ⟨P,hp⟩ := he
    exact (irreducible_natDegree_pos (hs P hp).2).trans
      (single_le_sum (f:=fun P : K[X] => P.natDegree) (fun _ _ => Nat.zero_le _) hp)

theorem symbol_res (ho : Odd (Fintype.card K)) (hs : nice S) (f : K[X]) :
    symbol S f = (quadraticChar K ((full S).resultant f) : ℝ) := by
  have hw : ∏ P ∈ S, P.leadingCoeff ≠ 0 := prod_ne_zero_iff.mpr
    fun P hp => by rw [(hs P hp).1.leadingCoeff];exact one_ne_zero
  rw [symbol,full,resultant_prod_left _ _ _ _ hw le_rfl,map_prod,Int.cast_prod]
  exact prod_congr rfl fun P hp => by rw [FqtPellet.eta_res ho (hs P hp).1 (hs P hp).2]

theorem coeffA_abs (ho : Odd (Fintype.card K)) (hs : nice S) (n : ℕ) :
    ‖coeffA (full S) n‖ = |∑ f ∈ mon n, symbol S f| := by
  let c := quadraticChar K ((-1:K) ^ (n*(full S).natDegree))
  have hc : ‖(c:ℂ)‖ = 1 := by
    rcases (show c = 1 ∨ c = -1 from quadraticChar_dichotomy (by simp)) with h|h <;> simp [h]
  have ht (f : K[X]) (hf : f ∈ mon n) : twist (full S) f = (c:ℂ) * (symbol S f:ℂ) := by
    have hd := (mem_mon_iff.mp hf).2
    rw [twist,symbol_res ho hs,resultant_comm f,map_mul,Int.cast_mul,Complex.ofReal_intCast,hd]
  rw [coeffA,sum_congr rfl ht,← mul_sum,norm_mul,hc,one_mul,← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs]

theorem zero_local (ho : Odd (Fintype.card K)) (hm : P.Monic) (hi : Irreducible P) (a : K[X]) :
    avg P.natDegree (fun x => (FqtPellet.eta P (a+x):ℝ)) = 0 := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  let e := Equiv.addLeft (AdjoinRoot.mk P a)
  have hh : Odd (Fintype.card (AdjoinRoot P)) := by rw [root_card hm];exact ho.pow
  have he (x : K[X]) : (FqtPellet.eta P (a+x):ℝ) = chi (e (AdjoinRoot.mk P x)) := by
    rw [eta_root,map_add]
    rfl
  rw [avg_root hm (v:=fun x => chi (e x)) he, Equiv.sum_comp e chi]
  simp only [chi,← Int.cast_sum,quadraticChar_sum_zero (charNotTwo hh),Int.cast_zero,mul_zero]

theorem zero_full (ho : Odd (Fintype.card K)) (hs : nice S) (he : S.Nonempty)
    (h : wt S ≤ n) (a : K[X]) :
    avg n (fun x => symbol S (a+x)) = 0 := by
  let v := fun P x => (FqtPellet.eta P (a+x):ℝ)
  have hv (P) (_ : P ∈ S) : perP P (v P) := by
    intro x y hh
    simpa only [v,factor,add_comm _ a,pow_one] using factor_per P a 1 x y hh
  have hh := sub_eq_zero.mp (abs_eq_zero.mp (err_zero hs hv h))
  obtain ⟨P,hp⟩ := he
  exact hh.trans (prod_eq_zero hp (zero_local ho (hs P hp).1 (hs P hp).2 a))

theorem coeffA_trunc (ho : Odd (Fintype.card K)) (hs : nice S) (he : S.Nonempty)
    (h : wt S ≤ n) : coeffA (full S) n = 0 := by
  apply norm_eq_zero.mp
  rw [coeffA_abs ho hs, abs_eq_zero,mon,sum_image]
  · have hg := zero_full ho hs he h (X^n)
    rw [avg] at hg
    exact (mul_eq_zero.mp hg).resolve_left (by positivity)
  · exact fun _ _ _ _ h => add_left_cancel h

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Euler
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Shift
variable {S : Finset K[X]} {n t m R : ℕ}

theorem monic_bound (ho : Odd (Fintype.card K)) (hs : nice S) (he : S.Nonempty) (n : ℕ) :
    ‖coeffA (full S) n‖ ≤ (Nat.choose (wt S) n:ℝ) * (Real.sqrt (Fintype.card K))^n := by
  obtain ⟨hm,hf,hd,hpos⟩ := prod_props hs he
  exact principal_bound ho hm hf (by omega) (fun _ h => coeffA_trunc ho hs he h.le) n

end Euler
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Sign
open Euler

variable {ι κ : Type} [Fintype ι] [Fintype κ] {z : ι → ℂ} {w : κ → ℂ}
    {x B C : ℝ} {r k : ℕ}

def woven (z : ι → ℂ) (w : κ → ℂ) (k r : ℕ) : ((Fin k → ι) ⊕ κ) → ℂ :=
  Sum.elim (fun f => ∏ i, z (f i)^r) w

theorem woven_trace (z : ι → ℂ) (w : κ → ℂ) (k r n : ℕ) :
    tracePow (woven z w k r) n = (tracePow z (r*n))^k + tracePow w n := by
  rw [tracePow,Fintype.sum_sum_type,tracePow,Fintype.sum_pow]
  simp only [woven,Sum.elim_inl,Sum.elim_inr,prod_pow,pow_mul,tracePow]

theorem power_bound (hr : 0 < r) (hx : 0 < x) (hB : 0 < B)
    (h : ∀ n, 0 < n → ‖(tracePow z (r*n))^k + tracePow w n‖ ≤ C * (x^k * B)^(r*n))
    (i : ι) : ‖z i‖^k ≤ x^k * B := by
  have he (n) (hn : 0 < n) : ‖tracePow (woven z w k r) n‖ ≤ C * ((x^k * B)^r)^n := by
    rw [woven_trace,← pow_mul]
    exact h n hn
  have h' := descend (z:=woven z w k r) (x:=(x^k * B)^r) (C:=C) (by decide : 0 < 1)
    (by positivity) (by simpa only [one_mul] using he) (Sum.inl (fun _ => i))
  simp only [woven, Sum.elim_inl,prod_const,card_univ,Fintype.card_fin,norm_pow] at h'
  rw [← pow_mul, mul_comm r k, pow_mul] at h'
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr.ne').mp h'

def Amplified (z : ι → ℂ) (x B : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ r : ℕ, 0 < r ∧ ∃ l : ℕ, ∃ (w : Fin l → ℂ) (C : ℝ),
    ∀ n, 0 < n → ‖(tracePow z (r*n)) ^ k + tracePow w n‖ ≤ C * (x^k * B)^(r*n)

theorem amp (hx : 0 < x) (hB : 0 < B) (h : Amplified z x B) (i : ι) : ‖z i‖ ≤ x := by
  by_contra! h'
  have h1 := (one_lt_div hx).mpr h'
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt B h1
  obtain ⟨r,hr,l,w,C,hh⟩ := h (k+2) (by omega)
  have hh' := power_bound hr hx hB hh i
  have he := hk.trans_le (pow_le_pow_right₀ h1.le (show k ≤ k+2 by omega))
  rw [div_pow,lt_div_iff₀ (by positivity),mul_comm] at he
  exact he.not_ge hh'

theorem trace_bound (hx : 0 < x) (hB : 0 < B) (h : Amplified z x B) (n : ℕ) :
    ‖tracePow z n‖ ≤ (Fintype.card ι:ℝ) * x^n := by
  apply (norm_sum_le _ _).trans
  rw [← card_univ, ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (amp hx hB h _) _

end Sign
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Sign
open Euler

variable {V : Type} [Fintype V]

def orthogonal (M : V → V → ℂ) : Prop :=
  ∀ x y, (∑ i, M i x * starRingEnd ℂ (M i y)) =
    if x = y then (Fintype.card V:ℂ) else 0

def applyRow (M : V → V → ℂ) (f : V → ℂ) (i : V) : ℂ := ∑ j, M i j * f j

def energy (f : V → ℂ) : ℝ := ∑ x, ‖f x‖^2

theorem square_eq (c : ℂ) : ((‖c‖^2:ℝ):ℂ) = c * starRingEnd ℂ c := by
  rw [Complex.sq_norm,Complex.mul_conj]

theorem parseval {M : V → V → ℂ} (h : orthogonal M) (f : V → ℂ) :
    energy (applyRow M f) = (Fintype.card V:ℝ) * energy f := by
  have hs (x y : V) :
      (∑ i, M i x * f x * starRingEnd ℂ (M i y * f y)) =
        (if x = y then (Fintype.card V:ℂ) else 0) * f x * starRingEnd ℂ (f y) := by
    rw [← h, sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by rw [map_mul];ring
  apply Complex.ofReal_injective
  unfold energy applyRow
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,square_eq,map_sum,
    sum_mul_sum]
  rw [sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [hs]
  simp [ite_mul,mul_assoc]

end Sign
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Sign
open Euler

def rootScale (q d : ℕ) := Real.sqrt (q:ℝ)^d

def Traces (s : ℕ → ℂ) (M : ℕ) : Prop :=
  ∃ l : ℕ, l ≤ M ∧ ∃ z : Fin l → ℂ, ∀ n, 0 < n → s n = tracePow z n

end Sign
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Shift

def top (ψ : AddChar K ℂ) (d : ℕ) (b : K) (f : K[X] → ℝ) : ℂ :=
  ∑ x ∈ low d, (f x:ℂ) * ψ (b*x.coeff (d-1))

theorem nontrivial_char (K : Type) [Field K] [Fintype K] :
    ∃ ψ : AddChar K ℂ, ψ.IsPrimitive := by
  let : Nontrivial (AddChar K ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq];exact Fintype.one_lt_card)
  obtain ⟨ψ,hψ⟩ := exists_ne (1:AddChar K ℂ)
  exact ⟨ψ,AddChar.IsPrimitive.of_ne_one hψ⟩

theorem trim (d : ℕ) :
    ((low (F:=K) (d+1)).filter (fun f => f.coeff d = 0)) = low d := by
  ext x
  rw [mem_filter,mem_low_iff_degree_lt,mem_low_iff_degree_lt]
  constructor
  · rintro ⟨hh,he⟩
    rw [degree_lt_iff_coeff_zero] at hh ⊢
    intro n hn
    rcases hn.eq_or_lt with rfl|hl
    · exact he
    · exact hh n hl
  · intro h
    exact ⟨h.trans (by exact_mod_cast Nat.lt_succ_self d),coeff_eq_zero_of_degree_lt h⟩

theorem whole (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (d : ℕ) (f : K[X] → ℝ) :
    ∑ b : K, top ψ (d+1) b f = (Fintype.card K:ℂ) * ∑ x ∈ low d, (f x:ℂ) := by
  unfold top
  rw [sum_comm,← trim d,sum_filter,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,Nat.add_sub_cancel,AddChar.sum_mulShift _ hψ]
  split <;> simp [mul_comm]

theorem one_step (ψ : AddChar K ℂ) (hψ : ψ.IsPrimitive) (d : ℕ) (f : K[X] → ℝ) :
    ((avg d f - avg (d+1) f:ℝ):ℂ) = ((Fintype.card K:ℂ)^(d+1))⁻¹ *
      ∑ b ∈ univ.erase (0:K), top ψ (d+1) b f := by
  have h0 : top ψ (d+1) 0 f = ∑ x ∈ low (d+1), (f x:ℂ) := by simp [top]
  rw [sum_erase_eq_sub (mem_univ (0:K)),whole ψ hψ,h0,mul_sub]
  have hp : (Fintype.card K:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change (((Fintype.card K:ℝ)^(-(d:ℤ)) * ∑ x ∈ low d, f x -
    (Fintype.card K:ℝ)^(-((d+1:ℕ):ℤ)) * ∑ x ∈ low (d+1), f x : ℝ):ℂ) = _
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum, zpow_neg,zpow_natCast,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [pow_succ]
  field_simp

theorem step_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (d : ℕ) (f : K[X] → ℝ)
    {bnd : ℝ} (hb : 0 ≤ bnd)
    (hw : ∀ b : K, b ≠ 0 → ‖top ψ (d+1) b f‖ ≤ bnd) :
    |avg d f - avg (d+1) f| ≤ ((Fintype.card K:ℝ)^(d+1))⁻¹ * ((Fintype.card K:ℝ)*bnd) := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,one_step ψ hψ,norm_mul,norm_inv,norm_pow,
    Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun b h => hw b (mem_erase.mp h).1)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hb

theorem gap_bound {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {t d : ℕ} (hd : t ≤ d) (f : K[X] → ℝ)
    {bnd : ℕ → ℝ} (hb : ∀ i, 0 ≤ bnd i)
    (hw : ∀ i ∈ Ioc t d, ∀ b : K, b ≠ 0 → ‖top ψ i b f‖ ≤ bnd i) :
    |avg t f - avg d f| ≤
      ∑ i ∈ Ioc t d, ((Fintype.card K:ℝ)^i)⁻¹ * ((Fintype.card K:ℝ)*bnd i) := by
  rw [abs_sub_comm,← sum_Ico_sub (fun i => avg i f) hd]
  have he : Ioc t d = Ico (t+1) (d+1) := by ext; simp
  rw [he,← sum_Ico_add' (fun i => ((Fintype.card K:ℝ)^i)⁻¹ * ((Fintype.card K:ℝ)*bnd i)) t d 1]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i hi => ?_
  rw [abs_sub_comm]
  have := mem_Ico.mp hi
  exact step_bound hψ _ f (hb _) (hw _ (mem_Ioc.mpr ⟨by omega,by omega⟩))

end Wave
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Shift

variable {S : Finset K[X]} {w s : K[X] → ℕ} {u : K[X] → K[X] → ℝ} {t m d : ℕ}

def limit (K : Type) [Fintype K] (M d : ℕ) : ℝ :=
  (M.choose d:ℝ) * (Real.sqrt (Fintype.card K))^d

def TopBound (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ (t : ℕ) (S : Finset K[X]) (w s : K[X] → ℕ) (u : K[X] → K[X] → ℝ),
    Inputs t S w s u → ∀ d ∈ Ioc t (wt S), ∀ ψ : AddChar K ℂ, ψ.IsPrimitive →
      ∀ b : K, b ≠ 0 → ‖top ψ d b (value S u)‖ ≤ limit K (weighted S w) d

theorem top_to_tail {x : ℝ} (hx : 0 < x) (hm : d ≤ m) (t : ℕ) :
    (∑ i ∈ Ioc t d, (x^i)⁻¹ * (x * ((m.choose i : ℝ) * (Real.sqrt x)^i))) ≤
      x * ∑ i ∈ Icc (t-1) m, (m.choose i:ℝ) * x^(-(i:ℝ)/2) := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show Ioc t d ⊆ Icc (t-1) m from
    fun i hi => by have := mem_Ioc.mp hi;rw [mem_Icc];omega) (by intros;positivity))
  refine sum_le_sum fun i _ => ?_
  rw [show (x^i)⁻¹ * (x * ((m.choose i : ℝ) * (Real.sqrt x)^i)) =
    x * ((m.choose i : ℝ) * ((x^i)⁻¹ * (Real.sqrt x)^i)) by ring]
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx.le,← Real.rpow_natCast x i,← Real.rpow_neg hx.le,
    ← Real.rpow_add hx]
  exact le_of_eq (by ring_nf)

theorem via_top {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (h : Inputs t S w s u)
    (hw : ∀ d ∈ Ioc t (wt S), ∀ b : K, b ≠ 0 →
        ‖top ψ d b (value S u)‖ ≤ limit K (weighted S w) d) (ht : t ≤ wt S) :
    let x := (Fintype.card K:ℝ)
    let M := weighted S w
    err t S u ≤ x * ∑ i ∈ Icc (t-1) M, (M.choose i:ℝ)*x^(-(i:ℝ)/2) := by
  intro x M
  have hm : wt S ≤ M := sum_le_sum (fun P hp => Nat.le_mul_of_pos_right P.natDegree (h.slots P hp))
  have he := sub_eq_zero.mp (abs_eq_zero.mp (err_zero (u:=u) h.primes
    (fun P hp => (h.shape P hp).periodic) le_rfl))
  rw [err,← he]
  apply (gap_bound hψ ht (value S u) (bnd:=limit K M) (by intro; unfold limit; positivity) hw).trans
  exact top_to_tail (by positivity) hm t

theorem from_top (hq : (600*Real.exp 1*ringChar K:ℝ)^2 < Fintype.card K) (hw : TopBound K) :
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ShortBound K ε E := by
  let x := (Fintype.card K:ℝ)
  have hx : 1 < x := by unfold x;exact_mod_cast Fintype.one_lt_card (α:=K)
  have hx0 := zero_lt_one.trans hx
  have hp := (CharP.char_is_prime K (ringChar K)).pos
  have hs : (600:ℝ)*Real.exp 1*ringChar K < Real.sqrt x := (Real.lt_sqrt (by positivity)).mpr hq
  have hlog := Real.log_pos ((one_lt_div (by positivity :
    (0:ℝ) < 600*Real.exp 1*ringChar K)).mpr hs)
  obtain ⟨ψ,hψ⟩ := nontrivial_char K
  refine ⟨_,x*Real.sqrt x,div_pos hlog (Real.log_pos hx),by positivity,?_⟩
  intro t S w s u hi
  rcases le_total (wt S) t with h|h
  · rw [err_zero hi.primes (fun P hp => (hi.shape P hp).periodic) h]
    positivity
  have hm : wt S ≤ weighted S w := sum_le_sum
    (fun P hp => Nat.le_mul_of_pos_right P.natDegree (hi.slots P hp))
  apply (via_top hψ hi (fun d hd => hw t S w s u hi d hd ψ hψ) h).trans
  rw [mul_assoc x (Real.sqrt x)]
  apply mul_le_mul_of_nonneg_left _ hx0.le
  have hh := tail_to_power hx hq hi.pos ((hi.pos.trans h).trans hm) hp hi.limit
  rw [mul_assoc 2 (Real.sqrt x)] at hh
  exact le_of_mul_le_mul_left hh (by norm_num)

end Wave
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Sign
open Euler

variable {K : Type} [Field K] [Fintype K] {V : Type} [Fintype V] {k d : ℕ}

omit [Fintype K] in
theorem map_adds {ι : Type} (ψ : AddChar K ℂ) (s : Finset ι) (f : ι → K) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

def weight (w : Fin (k+1) → V → ℂ) (M : Fin k → V → V → ℂ) (x : Fin (k+1) → V) : ℂ :=
  (∏ i, w i (x i)) * ∏ i, M i (x i.castSucc) (x i.succ)

def firstRow (w : Fin (k+1) → V → ℂ) (M : Fin k → V → V → ℂ) (a : V) : ℂ :=
  ∑ x : Fin k → V, weight w M (Fin.cons a x)

theorem sum_cons (G : (Fin (k+1) → V) → ℂ) :
    ∑ x, G x = ∑ a : V, ∑ x : Fin k → V, G (Fin.cons a x) := by
  rw [← Fintype.sum_prod_type (f:=fun p : V × (Fin k → V) => G (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (n:=k) (fun _ => V)) _ _ fun p => rfl).symm

theorem firstRow_next (w : Fin (k+1+1) → V → ℂ) (M : Fin (k+1) → V → V → ℂ)
    (a : V) :
    firstRow w M a = w 0 a * applyRow (M 0)
      (firstRow (fun i => w i.succ) (fun i => M i.succ)) a := by
  unfold firstRow applyRow
  rw [sum_cons,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [weight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,
    ← Fin.succ_castSucc]
  ring

end Sign
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {P B a r : K[X]} {m n d : ℕ} {f g : K[X] → ℝ}

def char (P a x : K[X]) : ℝ := (FqtPellet.eta P (x+a) : ℝ)
def keep (P a x : K[X]) : ℝ := if P ∣ x+a then 0 else 1

inductive Pure : ℕ → (K[X] → ℝ) → Prop
  | const {c : ℝ} (h : |c| ≤ 1) : Pure 0 (fun _ => c)
  | cons {P : K[X]} (a : K[X]) (hm : P.Monic) (hi : Irreducible P) {m : ℕ} {f : K[X] → ℝ}
      (rest : Pure m f) : Pure (P.natDegree + m) (fun x => char P a x * f x)

inductive Masked : ℕ → (K[X] → ℝ) → Prop
  | clean {m : ℕ} {f : K[X] → ℝ} (h : Pure m f) : Masked m f
  | avoid {P : K[X]} (a : K[X]) (hm : P.Monic) (hi : Irreducible P) {m : ℕ} {f : K[X] → ℝ}
      (rest : Masked m f) : Masked (P.natDegree + m) (fun x => keep P a x * f x)

section Basics
omit [DecidableEq K]
theorem char_le (hm : P.Monic) (hi : Irreducible P) (a x : K[X]) : |char P a x| ≤ 1 := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  rw [char,eta_root]
  exact chi_abs_le_one _

theorem Pure.le_one (h : Pure m f) (x : K[X]) : |f x| ≤ 1 := by
  induction h with
  | const h => exact h
  | cons a hm hi h ih =>
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (char_le hm hi _ _)).trans ih

theorem Masked.le_one (h : Masked m f) (x : K[X]) : |f x| ≤ 1 := by
  induction h with
  | clean h => exact h.le_one x
  | avoid a hm hi h ih =>
    simp only [keep]
    split <;> simp [ih]

omit [Fintype K]
theorem Pure.mul (h : Pure m f) (k : Pure n g) : Pure (m+n) (fun x => f x * g x) := by
  induction h with
  | @const c h =>
    rw [zero_add]
    induction k with
    | const k =>
      apply Pure.const
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h).trans k
    | @cons P a hm hi n g k ih =>
      simpa only [mul_left_comm c (char P a _)] using Pure.cons a hm hi ih
  | cons a hm hi h ih =>
    simp only [Nat.add_assoc,mul_assoc]
    exact Pure.cons a hm hi ih

theorem Masked.mul_active (h : Pure m f) (k : Masked n g) :
    Masked (m+n) (fun x => f x * g x) := by
  induction k with
  | clean k => exact .clean (h.mul k)
  | @avoid P a hm hi n g k ih =>
    rw [Nat.add_left_comm]
    simpa only [mul_left_comm (f _) (keep P a _)] using Masked.avoid a hm hi ih

theorem Masked.mul (h : Masked m f) (k : Masked n g) :
    Masked (m+n) (fun x => f x * g x) := by
  induction h with
  | clean h => exact mul_active h k
  | avoid a hm hi h ih =>
    simp only [Nat.add_assoc,mul_assoc]
    exact .avoid a hm hi ih

theorem Masked.one : Masked 0 (fun _ : K[X] => 1) := .clean (.const (by simp))

end Basics

omit [DecidableEq K] in
theorem mask_exp (hm : P.Monic) (hi : Irreducible P) (a : K[X]) (e : ℕ) :
    Masked (P.natDegree * place e) (factor P a e) := by
  by_cases he : e = 0
  · rw [show factor P a e = fun _ => 1 from funext (fun x => by simp [factor,he])]
    simpa [place,he] using (Masked.one (K:=K))
  rw [place,ite_eq_right he,Nat.mul_one]
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  by_cases ho : Odd e
  · have hs : factor P a e = fun x => char P a x * 1 := by
      funext x
      rw [factor,char,eta_root,pow_odd _ ho,mul_one]
    rw [hs]
    exact .clean (.cons a hm hi (.const (by simp)))
  have hs : factor P a e = fun x => keep P a x * 1 := by
    funext x
    rw [factor,keep,eta_root,pow_even _ ho he,mul_one]
    simp only [AdjoinRoot.mk_eq_zero]
  rw [hs]
  exact .avoid a hm hi Masked.one

theorem prep {S : Finset K[X]} {w s : K[X] → ℕ} {u : K[X] → K[X] → ℝ}
    (h : Shift.nice S) (hu : ∀ P ∈ S, Marked P (w P) (s P) (u P)) :
    ∃ m, m ≤ weighted S w ∧ Masked m (Shift.value S u) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,Nat.zero_le _,by rw [show Shift.value ∅ u = fun _ => 1 from funext (fun _ => by simp [Shift.value])]; exact Masked.one⟩
  | @insert P S hp ih =>
    obtain ⟨m,hm,hf⟩ := ih (fun Q hq => h Q (mem_insert_of_mem hq))
      (fun Q hq => hu Q (mem_insert_of_mem hq))
    obtain ⟨hP,hi⟩ := h P (mem_insert_self ..)
    obtain ⟨a,b,e,l,_,he,_,heq⟩ := hu P (mem_insert_self ..)
    have hpw := ((mask_exp hP hi a e).mul (mask_exp hP hi b l)).mul hf
    rw [show Shift.value (insert P S) u = _ from funext (fun x => (show Shift.value (insert P S) u x =
        (factor P a e x * factor P b l x) * Shift.value S u x by rw [Shift.value,prod_insert hp,heq]; rfl))]
    refine ⟨_,?_,hpw⟩
    · rw [weighted,sum_insert hp]
      exact Nat.add_le_add (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ he) hm

end Wave
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {P B a r : K[X]} {m n d : ℕ} {f g : K[X] → ℝ}

omit [DecidableEq K]
theorem char_sub (hm : P.Monic) (hi : Irreducible P) (a r B : K[X]) :
    ∃ m, m ≤ P.natDegree ∧ Pure m (fun x => char P a (r+B*x)) := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  by_cases h : AdjoinRoot.mk P B = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [show (fun x => char P a (r+B*x)) = fun _ => char P a r from
      funext fun x => by simp only [char,eta_root,map_add,map_mul,h,zero_mul,add_zero]]
    exact .const (char_le hm hi _ _)
  obtain ⟨c,hc⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.mk P (r+a)) / AdjoinRoot.mk P B)
  have hh (x : K[X]) : char P a (r+B*x) = char P c x * chi (AdjoinRoot.mk P B) := by
    have he : AdjoinRoot.mk P (r+B*x+a) = AdjoinRoot.mk P (x+c) * AdjoinRoot.mk P B := by
      rw [map_add (AdjoinRoot.mk P) x c,hc,add_mul,div_mul_cancel₀ _ h]
      simp only [map_add,map_mul]
      ring
    rw [char,char,eta_root,eta_root,he,chi_mul]
  refine ⟨P.natDegree,le_rfl,?_⟩
  simp_rw [hh]
  exact .cons c hm hi (.const (chi_abs_le_one _))

theorem keep_sub (hm : P.Monic) (hi : Irreducible P) (a r B : K[X]) :
    ∃ m, m ≤ P.natDegree ∧ Masked m (fun x => keep P a (r+B*x)) := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  by_cases h : AdjoinRoot.mk P B = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have he (x : K[X]) : P ∣ r+B*x+a ↔ P ∣ r+a := by
      simp only [← AdjoinRoot.mk_eq_zero,map_add,map_mul,h,zero_mul,add_zero]
    simp only [keep,he]
    apply Masked.clean
    apply Pure.const
    split <;> simp
  obtain ⟨c,hc⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.mk P (r+a)) / AdjoinRoot.mk P B)
  have he (x : K[X]) : P ∣ r+B*x+a ↔ P ∣ x+c := by
    have hb : AdjoinRoot.mk P (r+B*x+a) = AdjoinRoot.mk P (x+c) * AdjoinRoot.mk P B := by
      rw [map_add (AdjoinRoot.mk P) x c,hc,add_mul,div_mul_cancel₀ _ h]
      simp only [map_add,map_mul]
      ring
    rw [← AdjoinRoot.mk_eq_zero,hb,mul_eq_zero, or_iff_left h, AdjoinRoot.mk_eq_zero]
  refine ⟨P.natDegree,le_rfl,?_⟩
  simpa only [keep, he, mul_one, Nat.add_zero] using Masked.avoid c hm hi Masked.one

theorem Pure.sub (h : Pure m f) (r B : K[X]) :
    ∃ n, n ≤ m ∧ Pure n (fun x => f (r+B*x)) := by
  induction h with
  | const h => exact ⟨_,le_rfl,.const h⟩
  | cons a hm hi hc ih =>
    obtain ⟨i,hi,hp⟩ := char_sub hm hi a r B
    obtain ⟨j,hj,hq⟩ := ih
    exact ⟨_,Nat.add_le_add hi hj,hp.mul hq⟩

theorem Masked.sub (h : Masked m f) (r B : K[X]) :
    ∃ n, n ≤ m ∧ Masked n (fun x => f (r+B*x)) := by
  induction h with
  | clean h =>
    obtain ⟨n,hn,hq⟩ := h.sub r B
    exact ⟨n,hn,.clean hq⟩
  | avoid a hm hi hc ih =>
    obtain ⟨i,hi,hp⟩ := keep_sub hm hi a r B
    obtain ⟨j,hj,hq⟩ := ih
    exact ⟨_,Nat.add_le_add hi hj,hp.mul hq⟩

end Wave
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {P B a r : K[X]} {m n d : ℕ} {f g : K[X] → ℝ}

theorem mul_low_shift (hm : P.Monic) (hr : r ∈ low P.natDegree)
    (hd : P.natDegree ≤ d) (x : K[X]) :
    r + P*x ∈ low d ↔ x ∈ low (d - P.natDegree) := by
  have hr' : r.degree < d :=
    (mem_low_iff_degree_lt.mp hr).trans_le (by exact_mod_cast hd)
  rw [mem_low_iff_degree_lt,mem_low_iff_degree_lt]
  suffices P.degree + x.degree < d ↔ x.degree < ↑(d - P.natDegree) by
    rw [← degree_mul] at this
    rw [← this]
    exact ⟨fun h => by simpa using (degree_sub_le (r + P*x) r).trans_lt (max_lt h hr'),
      fun h => (degree_add_le _ _).trans_lt (max_lt hr' h)⟩
  by_cases h : x = 0
  · simp [h]
  rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree h,← Nat.cast_add]
  norm_cast
  omega

theorem mul_top_coeff (hm : P.Monic) (hr : r ∈ low P.natDegree)
    (hd : P.natDegree < d) {x : K[X]} (hx : x ∈ low (d - P.natDegree)) :
    (r+P*x).coeff (d-1) = x.coeff (d-P.natDegree-1) := by
  have hle : P.natDegree ≤ d-1 := by omega
  have hr' : r.degree < ↑(d-1) :=
    (mem_low_iff_degree_lt.mp hr).trans_le (by exact_mod_cast hle)
  rw [coeff_add,coeff_eq_zero_of_degree_lt hr',zero_add]
  by_cases hz : x = 0
  · simp [hz]
  have hl := (natDegree_lt_iff_degree_lt hz).mpr (mem_low_iff_degree_lt.mp hx)
  rcases (show x.natDegree ≤ d-P.natDegree-1 by omega).eq_or_lt with he|he
  · rw [show d-1 = P.natDegree+x.natDegree by omega, coeff_mul_degree_add_degree,
      hm,one_mul, ← he,coeff_natDegree]
  rw [coeff_eq_zero_of_natDegree_lt he,coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega : P.natDegree+x.natDegree < d-1))]

def partialTop (ψ : AddChar K ℂ) (d : ℕ) (b : K) (P a : K[X]) (f : K[X] → ℝ) : ℂ :=
  ∑ x ∈ (low d).filter (fun x => P ∣ x+a), (f x:ℂ) * ψ (b * x.coeff (d-1))

variable (ψ : AddChar K ℂ) (b : K)

theorem partial_eq (hm : P.Monic) (hd : P.natDegree < d) (a : K[X]) (f : K[X] → ℝ) :
    partialTop ψ d b P a f = top ψ (d-P.natDegree) b (fun x => f ((-a) % P + P*x)) := by
  let r := (-a) % P
  have hr : r ∈ low P.natDegree := mod_mem_low hm _
  have he : P ∣ r+a := by
    have hp := dvd_sub_comm.mp ((dvd_sub_iff_mod_eq hm hr).mpr (show (-a) % P = r from rfl))
    simpa using hp
  symm
  unfold partialTop top
  apply sum_bij (fun x _ => r + P*x)
  · intro x hx
    refine mem_filter.mpr ⟨(mul_low_shift hm hr hd.le x).mpr hx,?_⟩
    rw [add_right_comm]
    exact dvd_add he (dvd_mul_right P _)
  · intro x hx y hy h
    exact mul_left_cancel₀ hm.ne_zero (add_left_cancel h)
  · intro y hy
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    have hl : P ∣ y-r := by simpa using dvd_sub h2 he
    obtain ⟨x,hx⟩ := hl
    have hyx : r+P*x = y := by rw [← hx,add_sub_cancel]
    exact ⟨x,(mul_low_shift hm hr hd.le x).mp (hyx.symm ▸ h1),hyx⟩
  · intro x hx
    rw [mul_top_coeff hm hr hd hx]

theorem partial_short (hm : P.Monic) (hd : d ≤ P.natDegree) (a : K[X])
    (hb : ∀ x, |f x| ≤ 1) :
    ‖partialTop ψ d b P a f‖ ≤ 1 := by
  let s : Finset K[X] := (low d).filter (fun x => P ∣ x+a)
  have hs : s.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    obtain ⟨h3,h4⟩ := mem_filter.mp hy
    have hl : P ∣ x-y := by simpa using dvd_sub h2 h4
    by_contra hne
    have he := degree_le_of_dvd hl (sub_ne_zero.mpr hne)
    rw [degree_eq_natDegree hm.ne_zero] at he
    exact (he.trans_lt ((degree_sub_le x y).trans_lt
      (max_lt (mem_low_iff_degree_lt.mp h1) (mem_low_iff_degree_lt.mp h3)))).not_ge
      (by exact_mod_cast hd)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) (fun x _ => ?_)).trans
  · rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hs
  · simpa [norm_mul, AddChar.norm_apply] using hb x

end Wave
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Wave
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {P B a r : K[X]} {m n d : ℕ} {f g : K[X] → ℝ}

theorem boundary {k m d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    m.choose d + m.choose (d-k) ≤ (k+m).choose d := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_add,Nat.choose_succ_succ,Nat.succ_sub_succ_eq_sub,add_comm]
  refine Nat.add_le_add ?_ (Nat.choose_le_choose _ (Nat.le_add_left ..))
  by_cases h : l ≤ i
  · by_cases he : i-l ≤ m
    · have heg : i ≤ l+m := by omega
      rw [← Nat.choose_symm he, ← Nat.choose_symm heg,
        show m-(i-l) = l+m-i by omega]
      exact Nat.choose_le_choose _ (Nat.le_add_left ..)
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < i-l)]
      exact Nat.zero_le _
  · rw [Nat.sub_eq_zero_of_le (by omega : i ≤ l),Nat.choose_zero_right]
    exact Nat.choose_pos (by omega)

theorem limit_mono (K : Type) [Fintype K] (hl : m ≤ n) (d : ℕ) :
    limit K m d ≤ limit K n d :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ hl)) (by positivity)

theorem limit_add (K : Type) [Field K] [Fintype K] {k : ℕ} (hk : 0 < k) (hd : 0 < d) (m : ℕ) :
    limit K m d + limit K m (d-k) ≤ limit K (k+m) d := by
  have h : 1 ≤ Real.sqrt (Fintype.card K) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α:=K))
  have h1 := pow_le_pow_right₀ h (Nat.sub_le d k)
  unfold limit
  refine (add_le_add_right (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg (α:=ℝ) (m.choose (d-k)))) _).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast boundary (m:=m) hk hd) (by positivity)

theorem top_keep (ψ : AddChar K ℂ) (b : K) (d : ℕ) (P a : K[X]) (f : K[X] → ℝ) :
    top ψ d b (fun x => keep P a x * f x) =
      top ψ d b f - partialTop ψ d b P a f := by
  unfold top partialTop
  rw [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P ∣ x+a <;> simp [keep,h]

def PureBound (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∀ (m d : ℕ) (f : K[X] → ℝ), Pure m f → 0 < d →
    ∀ ψ : AddChar K ℂ, ψ.IsPrimitive → ∀ b : K, b ≠ 0 → ‖top ψ d b f‖ ≤ limit K m d

theorem masked_top (hw : PureBound K) {ψ : AddChar K ℂ} (hp : ψ.IsPrimitive)
    {b : K} (hb : b ≠ 0) (hd : 0 < d) (hf : Masked m f) :
    ‖top ψ d b f‖ ≤ limit K m d := by
  induction d using Nat.strong_induction_on generalizing m f with
  | ind d ih =>
    induction hf with
    | clean h => exact hw _ _ _ h hd _ hp b hb
    | @avoid P a hm hi m f hf ha =>
      have hP := irreducible_natDegree_pos hi
      rw [top_keep]
      apply (norm_sub_le _ _).trans
      apply le_trans _ (limit_add K hP hd m)
      refine add_le_add ha ?_
      rcases lt_or_ge P.natDegree d with h|h
      · rw [partial_eq ψ b hm h]
        obtain ⟨n,hn,hres⟩ := hf.sub ((-a) % P) P
        exact (ih (d-P.natDegree) (by omega) (by omega) hres).trans (limit_mono K hn _)
      · rw [Nat.sub_eq_zero_of_le h,limit,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul]
        exact partial_short ψ b hm h a hf.le_one

theorem from_pure (hw : PureBound K) : TopBound K := by
  intro t S w s u hi d hd ψ hp b hb
  obtain ⟨m,hm,hf⟩ := prep hi.primes hi.shape
  exact (masked_top hw hp hb (Nat.zero_le t |>.trans_lt (mem_Ioc.mp hd).1) hf).trans
    (limit_mono K hm _)

end Wave
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
namespace Fourier

variable {K : Type} [Field K] [Fintype K]

variable {L : Type} [Field L] [Fintype L] {ψ : AddChar K ℂ}

omit [Fintype K] in
theorem nontriv (hp : ψ.IsPrimitive) : ψ ≠ 1 := by
  simpa only [AddChar.mulShift_one] using hp (one_ne_zero : (1:K) ≠ 0)

theorem trace_prim [Algebra K L] (hp : ψ.IsPrimitive) :
    (ψ.compAddMonoidHom (Algebra.trace K L).toAddMonoidHom).IsPrimitive := by
  refine AddChar.IsPrimitive.of_ne_one fun he => nontriv hp ?_
  ext x
  obtain ⟨y,rfl⟩ := Algebra.trace_surjective K L x
  exact DFunLike.congr_fun he y

variable [DecidableEq L] {φ : AddChar L ℂ}

def gauss (φ : AddChar L ℂ) : ℂ := ∑ y, (chi y : ℂ) * φ y

theorem gauss_product (ho : Odd (Fintype.card L)) (hp : φ.IsPrimitive) :
    ‖gauss φ‖ = Real.sqrt (Fintype.card L) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  apply Complex.ofReal_injective
  rw [Sign.square_eq,gauss,map_sum,sum_mul_sum,Complex.ofReal_natCast]
  let U (y z : L) := (chi (y+z):ℂ) * chi z * φ y
  have h1 (z : L) :
      (∑ x, (chi x:ℂ) * φ x * starRingEnd ℂ ((chi z:ℂ)*φ z)) = ∑ y, U y z := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun y => ?_
    simp only [U,Equiv.coe_addRight,map_mul,Complex.conj_ofReal,← AddChar.map_neg_eq_conj]
    rw [show φ y = φ ((y+z) + -z) by simp, AddChar.map_add_eq_mul]
    ring
  have h2 (y : L) :
      (∑ z, U y z) = (if y = 0 then (Fintype.card L:ℂ) else 0) - φ y := by
    have hh : (∑ z : L, (chi (y+z):ℂ)*chi z) =
        (if y = 0 then (Fintype.card L:ℂ) else 0) - 1 := by
      have := congrArg (Complex.ofReal) (chi_corr ho (-y) 0)
      simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,
        Complex.ofReal_zero,Complex.ofReal_one,apply_ite Complex.ofReal,sub_neg_eq_add,sub_zero, add_comm _ y,
        neg_eq_zero] using this
    unfold U
    rw [← sum_mul,hh,sub_mul,one_mul,ite_mul]
    split <;> simp_all only [AddChar.map_zero_eq_one,mul_one,zero_mul]
  rw [sum_comm]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [h2]
  rw [sum_sub_distrib,AddChar.sum_eq_zero_of_ne_one (nontriv hp)]
  simp

theorem gauss_change (ho : Odd (Fintype.card L)) (φ : AddChar L ℂ) (x : L) :
    (chi x:ℂ) * gauss φ = ∑ y, (chi y:ℂ) * φ (x*y) := by
  by_cases h : x = 0
  · subst x
    simp only [gauss,chi,zero_mul,AddChar.map_zero_eq_one,mul_one,Complex.ofReal_intCast,
      ← Int.cast_sum, quadraticChar_sum_zero (charNotTwo ho),Int.cast_zero]
    simp
  rw [gauss,mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ x h) _ _ fun y => ?_
  simp only [Equiv.mulLeft₀_apply,chi_mul,Complex.ofReal_mul]
  have he : (chi x:ℂ)^2 = 1 := by exact_mod_cast chi_sq_one h
  rw [← mul_assoc,← mul_assoc,← sq,he,one_mul]

end Fourier
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
namespace Fourier

variable {K : Type} [Field K] [Fintype K]

structure Factor (K : Type) [Field K] where
  E : Type
  fld : Field E
  fin : Fintype E
  dec : DecidableEq E
  alg : Algebra K E
  α : E
  a : E

instance {K : Type} [Field K] (c : Factor K) : Field c.E := c.fld
instance {K : Type} [Field K] (c : Factor K) : Fintype c.E := c.fin
instance {K : Type} [Field K] (c : Factor K) : DecidableEq c.E := c.dec
instance {K : Type} [Field K] (c : Factor K) : Algebra K c.E := c.alg

def Factor.eval (c : Factor K) (x : K[X]) : c.E := aeval c.α x
def Factor.dim (c : Factor K) : ℕ := Module.finrank K c.E
def Factor.value (c : Factor K) (x : K[X]) : ℝ := chi (c.eval x + c.a)

theorem Factor.size (c : Factor K) : Fintype.card c.E = Fintype.card K ^ c.dim :=
  Module.card_eq_pow_finrank

theorem Factor.mk_place [DecidableEq K] {P : K[X]} (hm : P.Monic) (hi : Irreducible P)
    (a : K[X]) : ∃ c : Factor K, c.dim = P.natDegree ∧ c.value = Wave.char P a := by
  let : Fact (Irreducible P) := ⟨hi⟩
  let : Module.Finite K (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot P) := Classical.decEq _
  let c : Factor K := ⟨AdjoinRoot P, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root P,AdjoinRoot.mk P a⟩
  refine ⟨c,?_,?_⟩
  · change Module.finrank K (AdjoinRoot P) = _
    rw [(AdjoinRoot.powerBasis' hm).finrank,AdjoinRoot.powerBasis'_dim]
  · funext x
    change chi (aeval (AdjoinRoot.root P) x + AdjoinRoot.mk P a) = Wave.char P a x
    rw [Wave.char,eta_root,map_add,AdjoinRoot.aeval_eq]

variable {ι : Type} [Fintype ι] (C : ι → Factor K)
variable (ψ : AddChar K ℂ) (d : ℕ) (b : K)

def dim := ∑ i, (C i).dim
def value (x : K[X]) : ℝ := ∏ i, (C i).value x
def integral : ℂ := ∏ i, gauss (ψ.compAddMonoidHom (Algebra.trace K (C i).E).toAddMonoidHom)

theorem integral_norm (ho : Odd (Fintype.card K)) (hp : ψ.IsPrimitive) :
    ‖integral C ψ‖ = Real.sqrt (Fintype.card K) ^ dim C := by
  rw [integral,norm_prod,dim,← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [gauss_product (by rw [Factor.size];exact ho.pow) (trace_prim hp),Factor.size,Nat.cast_pow]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]

theorem of_pure [DecidableEq K] {m : ℕ} {f : K[X] → ℝ} (hp : Wave.Pure m f) :
    ∃ (ι : Type) (_ : Fintype ι) (C : ι → Factor K) (z : ℝ),
      |z| ≤ 1 ∧ m = dim C ∧ f = fun x => z * value C x := by
  induction hp with
  | @const z hz =>
    exact ⟨Empty,inferInstance,Empty.elim,z,hz,by simp [dim],by simp [value]⟩
  | @cons P a hm hi m f hp ih =>
    obtain ⟨ι,_,C,z,hz,rfl,rfl⟩ := ih
    obtain ⟨c,hc,he⟩ := Factor.mk_place hm hi a
    refine ⟨Unit ⊕ ι, inferInstance, Sum.elim (fun _ => c) C,z,hz,?_,?_⟩
    · simp [dim,Fintype.sum_sum_type,hc]
    · funext x
      simp only [value,Fintype.prod_sum_type,Fintype.prod_unique,Sum.elim_inl,Sum.elim_inr,he]
      ring

end Fourier
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
namespace Fourier

variable {K : Type} [Field K] [Fintype K]

variable {ι : Type} [Fintype ι] (C : ι → Factor K)
variable (ψ : AddChar K ℂ) (d : ℕ) (b : K)

abbrev Fiber := (i : ι) → (C i).E

def target (j : ℕ) : K := if d-1 = j then b else 0
def moment (y : Fiber C) (j : ℕ) : K :=
  ∑ i, Algebra.trace K (C i).E ((C i).α^j * y i)
def matchMoments (y : Fiber C) : Prop := ∀ j < d, moment C y j + target d b j = 0
def pairing (d : ℕ) (x : K[X]) (v : ℕ → K) : K := ∑ j ∈ range d, x.coeff j * v j

theorem pairing_eval {d : ℕ} (hd : 0 < d) [DecidableEq K] (y : Fiber C)
    {x : K[X]} (hx : x ∈ low d) :
    pairing d x (moment C y) = ∑ i, Algebra.trace K (C i).E ((C i).eval x * y i) := by
  have hl : x.natDegree < d := by
    by_cases h : x = 0
    · simpa [h] using hd
    exact (natDegree_lt_iff_degree_lt h).mpr (mem_low_iff_degree_lt.mp hx)
  unfold pairing moment
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Factor.eval,aeval_eq_sum_range' hl,sum_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul]

omit [Fintype K] in
theorem pairing_last {d : ℕ} (hd : 0 < d) (x : K[X]) :
    pairing d x (target d b) = b * x.coeff (d-1) := by
  rw [pairing,sum_eq_single_of_mem (d-1) (mem_range.mpr (by omega))]
  · simp [target,mul_comm]
  · intro j hj h
    simp [target,Ne.symm h]

omit [Fintype K] in
theorem pairing_add (x : K[X]) (v w : ℕ → K) :
    pairing d x (fun j => v j + w j) = pairing d x v + pairing d x w := by
  simp only [pairing,mul_add,sum_add_distrib]

variable [DecidableEq K]

theorem pairing_translate (v : ℕ → K) {j : ℕ} (hj : j < d) (u : K) :
    (∑ x ∈ low d, ψ (pairing d x v)) * ψ (u*v j) = ∑ x ∈ low d, ψ (pairing d x v) := by
  let a := Polynomial.C u * X^j
  have ha : a ∈ low d := mem_low_iff_degree_lt.mpr
    ((degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast hj))
  have he : pairing d a v = u*v j := by
    simp [pairing, a, ite_mul,hj]
  rw [sum_mul,← he]
  apply sum_bij (fun x _ => x+a)
  · intro x hx
    exact mem_low_iff_degree_lt.mpr ((degree_add_le _ _).trans_lt
      (max_lt (mem_low_iff_degree_lt.mp hx) (mem_low_iff_degree_lt.mp ha)))
  · exact fun _ _ _ _ he => add_right_cancel he
  · intro x hx
    exact ⟨x-a, mem_low_iff_degree_lt.mpr ((degree_sub_le _ _).trans_lt
      (max_lt (mem_low_iff_degree_lt.mp hx) (mem_low_iff_degree_lt.mp ha))), sub_add_cancel _ _⟩
  · intro x hx
    simp only [← AddChar.map_add_eq_mul,pairing,coeff_add,add_mul,sum_add_distrib]

theorem pairing_sum (hp : ψ.IsPrimitive) (v : ℕ → K) :
    ∑ x ∈ low d, ψ (pairing d x v) =
      if ∀ j < d, v j = 0 then (Fintype.card K:ℂ)^d else 0 := by
  split
  next h =>
    have hz (x : K[X]) : pairing d x v = 0 := sum_eq_zero fun j hj => by
      rw [h _ (mem_range.mp hj),mul_zero]
    simp [hz,card_low]
  next h =>
    push Not at h
    obtain ⟨j,hj,hn⟩ := h
    by_contra hne
    apply hp hn
    ext u
    change ψ (v j * u) = 1
    apply mul_left_cancel₀ hne
    rw [mul_comm (v j),pairing_translate _ _ _ hj,mul_one]

end Fourier
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
namespace Fourier

variable {K : Type} [Field K] [Fintype K]

variable {ι : Type} [Fintype ι] (C : ι → Factor K)
variable (ψ : AddChar K ℂ) (d : ℕ) (b : K)

def linear (y : Fiber C) : K := ∑ i, Algebra.trace K (C i).E ((C i).a * y i)
def mulSig (y : Fiber C) : ℂ := ∏ i, (chi (y i) : ℂ)
def dual : ℂ :=
  ∑ y : Fiber C, if matchMoments C d b y then mulSig C y * ψ (linear C y) else 0

theorem transform (ho : Odd (Fintype.card K)) (x : K[X]) :
    (value C x:ℂ) * integral C ψ = ∑ y : Fiber C,
      mulSig C y * ψ ((∑ i, Algebra.trace K (C i).E ((C i).eval x * y i)) + linear C y) := by
  let φ (i) := ψ.compAddMonoidHom (Algebra.trace K (C i).E).toAddMonoidHom
  have hh (i) : ((C i).value x:ℂ) * gauss (φ i) =
      ∑ z, (chi z:ℂ) * ψ (Algebra.trace K (C i).E (((C i).eval x + (C i).a) * z)) := by
    exact gauss_change (by rw [Factor.size];exact ho.pow) (φ i) _
  change (value C x:ℂ) * (∏ i, gauss (φ i)) = _
  rw [value,Complex.ofReal_prod,← prod_mul_distrib]
  simp_rw [hh]
  rw [Fintype.prod_sum (κ:=fun i => (C i).E)]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib,← Sign.map_adds]
  simp only [mulSig,linear,add_mul,map_add,sum_add_distrib]

variable [DecidableEq K]

theorem top_eq (ho : Odd (Fintype.card K)) (hp : ψ.IsPrimitive) {d : ℕ} (hd : 0 < d) :
    Wave.top ψ d b (value C) * integral C ψ = (Fintype.card K:ℂ)^d * dual C ψ d b := by
  have he (x : K[X]) (hx : x ∈ low d) :
      (value C x:ℂ) * ψ (b*x.coeff (d-1)) * integral C ψ =
        ∑ y : Fiber C, (mulSig C y * ψ (linear C y)) *
          ψ (pairing d x (fun j => moment C y j + target d b j)) := by
    rw [mul_right_comm,transform C ψ ho,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [pairing_add,pairing_eval _ hd _ hx,pairing_last _ hd,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  rw [Wave.top,sum_mul,sum_congr rfl he,sum_comm,dual,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum,pairing_sum _ _ hp]
  unfold matchMoments
  split <;> simp [mul_comm]

def DualBound (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ {ι : Type} [Fintype ι] (C : ι → Factor K) (ψ : AddChar K ℂ) (d : ℕ) (b : K),
    ψ.IsPrimitive → b ≠ 0 → 0 < d →
    ‖dual C ψ d b‖ ≤ ((dim C).choose d : ℝ) * Real.sqrt (Fintype.card K)^(dim C-d)

omit [DecidableEq K] in
theorem scales (m d : ℕ) :
    (Fintype.card K:ℝ)^d * ((m.choose d:ℝ)*Real.sqrt (Fintype.card K)^(m-d)) =
      Wave.limit K m d * Real.sqrt (Fintype.card K)^m := by
  by_cases h : d ≤ m
  · unfold Wave.limit
    have hx : (Fintype.card K:ℝ)^d = (Real.sqrt (Fintype.card K)^d)^2 := by
      rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
    rw [hx, sq,← Nat.add_sub_of_le h]
    simp only [Nat.add_sub_cancel_left,pow_add]
    ring
  · simp [Wave.limit,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem from_dual (ho : Odd (Fintype.card K)) (hw : DualBound K) : Wave.PureBound K := by
  intro m d f hf hd ψ hψ b hb
  obtain ⟨ι,_,C,z,hz,rfl,rfl⟩ := of_pure hf
  have h : ‖Wave.top ψ d b (value C)‖ ≤ Wave.limit K (dim C) d := by
    have hp : 0 < Real.sqrt (Fintype.card K)^dim C := by positivity
    apply le_of_mul_le_mul_right _ hp
    rw [← scales,← integral_norm C ψ ho hψ,← norm_mul,top_eq C ψ b ho hψ hd,norm_mul,norm_pow,
      Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hw C ψ d b hψ hb hd) (by positivity)
  rw [show Wave.top ψ d b (fun x => z*value C x) = (z:ℂ) * Wave.top ψ d b (value C) by
    simp only [Wave.top, Complex.ofReal_mul,mul_sum,mul_assoc],norm_mul,Complex.norm_real,
      Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans h

end Fourier
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
namespace Fourier

variable {K : Type} [Field K] [Fintype K]

variable {ι : Type} [Fintype ι] (C : ι → Factor K)
variable (ψ : AddChar K ℂ) (d : ℕ) (b : K)

def momentMap : Fiber C →ₗ[K] (Fin d → K) where
  toFun y j := moment C y j
  map_add' y z := by
    funext j
    simp only [moment, Pi.add_apply,mul_add,map_add,sum_add_distrib]
  map_smul' t y := by
    funext j
    simp only [moment,Pi.smul_apply, mul_smul_comm, map_smul, smul_sum, RingHom.id_apply]

def rhs : Fin d → K := fun j => -target d b j

omit [Fintype K] in
theorem match_iff (y : Fiber C) : matchMoments C d b y ↔ momentMap C d y = rhs d b := by
  constructor
  · intro h
    ext j
    exact eq_neg_of_add_eq_zero_left (h j j.isLt)
  · intro h j hj
    exact add_eq_zero_iff_eq_neg.mpr (congrFun h ⟨j,hj⟩)

def times (y : Fiber C) (n : ℕ) : Fiber C := fun i => (C i).α^n * y i

omit [Fintype K] in
theorem advance (y : Fiber C) (j n : ℕ) :
    moment C (times C y n) j = moment C y (j+n) := by
  simp only [moment,times,pow_add,mul_assoc]

variable {C d b} {y : Fiber C}

omit [Fintype K] in
theorem solvable (hb : b ≠ 0) (h : matchMoments C d b y) (u : Fin d → K)
    (n : ℕ) (hn : n ≤ d) :
    ∃ z : Fiber C, ∀ j : Fin d, j.val < n → momentMap C d z j = u j := by
  induction n with
  | zero => exact ⟨0,fun j hj => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih (by omega)
    let i : Fin d := ⟨n, hn⟩
    let t := (u i - momentMap C d z i) / (-b)
    let v := times C y (d-1-n)
    have vj (j : Fin d) (hl : j.val ≤ n) :
        momentMap C d v j = if j.val = n then -b else 0 := by
      change moment C (times C y _) _ = _
      rw [advance, eq_neg_of_add_eq_zero_left (h _ (by omega)),target]
      split_ifs <;> first | rfl | omega | exact neg_zero
    refine ⟨z + t • v, ?_⟩
    intro j hj
    rw [map_add, Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul,vj j (by omega)]
    rcases (show j.val ≤ n by omega).eq_or_lt with he|he
    · rw [ite_eq_left he, show j = i from Fin.ext he]
      unfold t
      rw [div_mul_cancel₀ _ (neg_ne_zero.mpr hb),add_sub_cancel]
    · rw [ite_eq_right he.ne,mul_zero,add_zero,hz j he]

omit [Fintype K] in
theorem surj (hb : b ≠ 0) (h : matchMoments C d b y) :
    Function.Surjective (momentMap C d) := by
  intro u
  obtain ⟨z, hz⟩ := solvable hb h u d le_rfl
  exact ⟨z,funext fun j => hz j j.isLt⟩

omit [Fintype K] in
theorem fiber_rank (hb : b ≠ 0) (h : matchMoments C d b y) :
    d + Module.finrank K (LinearMap.ker (momentMap C d)) = dim C := by
  have eq := (momentMap C d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surj hb h),finrank_top,Module.finrank_pi,
    Fintype.card_fin,Module.finrank_pi_fintype] at eq
  exact eq

abbrev Solutions (C : ι → Factor K) (d : ℕ) (b : K) := {x : Fiber C // matchMoments C d b x}

def translate (h : matchMoments C d b y) :
    LinearMap.ker (momentMap C d) ≃ Solutions C d b where
  toFun z := ⟨z.val + y, by
    rw [match_iff,map_add, LinearMap.mem_ker.mp z.property,zero_add]
    exact (match_iff ..).mp h⟩
  invFun x := ⟨x.val - y, by
    rw [LinearMap.mem_ker,map_sub,(match_iff ..).mp x.property,(match_iff ..).mp h,sub_self]⟩
  left_inv z := Subtype.ext (add_sub_cancel_right _ _)
  right_inv z := Subtype.ext (sub_add_cancel _ _)

theorem size_solutions (hb : b ≠ 0) (h : matchMoments C d b y) :
    Fintype.card (Solutions C d b) = Fintype.card K ^ (dim C-d) := by
  rw [← Fintype.card_congr (translate h),Module.card_eq_pow_finrank (K:=K),
    ← fiber_rank hb h, Nat.add_sub_cancel_left]

end Fourier
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof
namespace Fourier

variable {K : Type} [Field K] [Fintype K]

variable {ι : Type} [Fintype ι] (C : ι → Factor K)
variable (ψ : AddChar K ℂ) (d : ℕ) (b : K)

omit [Fintype K] in
theorem as_fiber : dual C ψ d b =
    ∑ y : Solutions C d b, mulSig C y.val * ψ (linear C y.val) := by
  rw [dual, ← sum_filter]
  exact sum_subtype _ (fun x => by simp only [mem_filter,mem_univ,true_and])
    (fun y => mulSig C y * ψ (linear C y))

omit [Fintype K] in
theorem mulSig_norm (y : Fiber C) : ‖mulSig C y‖ ≤ 1 := by
  rw [mulSig,norm_prod]
  refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i hi
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact chi_abs_le_one _

variable {d b C}

omit [Fintype K] in
theorem no_fiber (h : ¬∃ y, matchMoments C d b y) : dual C ψ d b = 0 :=
  sum_eq_zero fun y _ => ite_eq_right (fun h' => h ⟨y,h'⟩)

theorem sole (hb : b ≠ 0) (hle : dim C ≤ d) :
    ‖dual C ψ d b‖ ≤ ((dim C).choose d : ℝ) * Real.sqrt (Fintype.card K)^(dim C-d) := by
  by_cases h : ∃ y, matchMoments C d b y
  · obtain ⟨y,hy⟩ := h
    have hh := fiber_rank hb hy
    have he : dim C = d := by omega
    rw [as_fiber]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) fun x _ => ?_).trans
    · rw [sum_const,card_univ,size_solutions hb hy,he]
      simp
    · rw [norm_mul,AddChar.norm_apply,mul_one]
      exact mulSig_norm C _
  rw [no_fiber ψ h,norm_zero]
  positivity

def NonemptyBound (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ {ι : Type} [Fintype ι] (C : ι → Factor K) (ψ : AddChar K ℂ) (d : ℕ) (b : K),
    ψ.IsPrimitive → b ≠ 0 → 0 < d → d < dim C → (∃ y, matchMoments C d b y) →
    ‖dual C ψ d b‖ ≤ ((dim C).choose d : ℝ) * Real.sqrt (Fintype.card K)^(dim C-d)

theorem complete_dual (h : NonemptyBound K) : DualBound K := by
  intro ι _ C ψ d b hp hb hd
  rcases lt_or_ge d (dim C) with h'|h'
  · by_cases hs : ∃ y, matchMoments C d b y
    · exact h C ψ d b hp hb hd h' hs
    rw [no_fiber ψ hs,norm_zero]
    positivity
  · exact sole ψ hb h'

theorem all_long (h : ∀ (K : Type) [Field K] [Fintype K],
    Odd (Fintype.card K) → (600 * Real.exp 1 * ringChar K:ℝ)^2 < Fintype.card K →
      NonemptyBound K) : ShortInput := by
  intro K _ _ p ch hp ho hq
  have hc : Odd (Fintype.card K) := by
    obtain ⟨e,_,he⟩ := FiniteField.card K p
    rw [he]
    exact ho.pow
  rw [← ringChar.eq K p] at hq
  exact Wave.from_top hq
    (Wave.from_pure (from_dual hc (complete_dual (h K hc hq))))

end Fourier
end TgfqtLongProof
end
