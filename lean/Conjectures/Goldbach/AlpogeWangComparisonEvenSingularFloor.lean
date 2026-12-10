import Mathlib
open Finset ArithmeticFunction
namespace WangSquarefree
private noncomputable def sf (f : ℕ → ℝ) (q : ℕ) : ℝ := if Squarefree q then ∏ p ∈ q.primeFactors,f p else 0
private lemma sf_one (f) : sf f 1=1 := by simp [sf]
private lemma sf_prime (f) {p : ℕ} (hp : p.Prime) : sf f p=f p := by simp [sf,hp.squarefree,hp.primeFactors]
private lemma convolution (f g : ℕ → ℝ) (q : ℕ) :
    sf (fun p => f p+g p) q = ∑ d ∈ q.divisors,if (q/d).Coprime d then sf f d * sf g (q/d) else 0 := by
  classical
  let F := prodPrimeFactors f
  let G := prodPrimeFactors g
  by_cases hq : Squarefree q
  · have H := (IsMultiplicative.prodPrimeFactors f).prodPrimeFactors_add_of_squarefree (IsMultiplicative.prodPrimeFactors g) hq
    rw [prodPrimeFactors_apply hq.ne_zero,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d m => F d * G m)] at H
    rw [sf,if_pos hq]
    calc
      _ = ∏ p ∈ q.primeFactors,(F+G) p := by
        apply prod_congr rfl; intro p hp
        have h := Nat.prime_of_mem_primeFactors hp
        simp [F,G,h.ne_zero,h.primeFactors]
      _ = _ := H
      _ = _ := by
        apply sum_congr rfl; intro d hd
        have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
        have ⟨hc,hd',hm⟩ := Nat.squarefree_mul_iff.mp (eq.symm ▸ hq : Squarefree (d*(q/d)))
        rw [if_pos (Nat.Coprime.symm hc)]
        simp only [ite_true,sf,hd',hm,F,G,prodPrimeFactors_apply hd'.ne_zero,prodPrimeFactors_apply hm.ne_zero]
  · rw [sf,if_neg hq]
    symm
    apply sum_eq_zero; intro d hd
    by_cases h : (q/d).Coprime d
    · rw [if_pos h]
      by_cases hd' : Squarefree d
      · have hm : ¬ Squarefree (q/d) := fun hm => hq ((Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)) ▸ Nat.squarefree_mul_iff.mpr ⟨h.symm,hd',hm⟩)
        simp [sf,hm]
      · simp [sf,hd']
    · simp [h]
private lemma hyperbola (F : ℕ → ℕ → ℝ) (R : ℕ) :
    (∑ q ∈ Icc 1 R,∑ d ∈ q.divisors,F d (q/d)) = ∑ d ∈ Icc 1 R,∑ m ∈ Icc 1 (R/d), F d m := by
  classical
  let J := Icc 1 R
  have row (q) (hq:q∈J) : q.divisors = J.filter (· ∣ q) := by
    have ⟨lo,hi⟩ := mem_Icc.mp hq
    ext d
    exact ⟨fun h => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,(Nat.le_of_dvd lo (Nat.dvd_of_mem_divisors h)).trans hi⟩,Nat.dvd_of_mem_divisors h⟩,
      fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,Nat.ne_of_gt lo⟩⟩
  change (∑ q ∈ J,_) = ∑ d ∈ J,_
  rw [sum_congr rfl (fun q hq => by rw [row q hq,sum_filter]),sum_comm]
  apply sum_congr rfl; intro d hd
  rw [←sum_filter]
  have dp := (mem_Icc.mp hd).1
  symm
  refine sum_nbij (fun m => d*m) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨lo,hi⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos dp lo,by simpa [mul_comm] using (Nat.le_div_iff_mul_le dp).mp hi⟩,dvd_mul_right ..⟩
  · intro m _ l _ h; exact Nat.eq_of_mul_eq_mul_left dp h
  · intro q h
    obtain ⟨hI,dv⟩ := mem_filter.mp (mem_coe.mp h)
    have lo := (mem_Icc.mp hI).1
    exact ⟨q/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo dv) dp,Nat.div_le_div_right (mem_Icc.mp hI).2⟩,Nat.mul_div_cancel' dv⟩
  · intro m _; simp [Nat.mul_div_cancel_left _ dp]
private lemma summed (f g : ℕ → ℝ) (R : ℕ) :
    ∑ q ∈ Icc 1 R,sf (fun p => f p+g p) q =
    ∑ d ∈ Icc 1 R,sf f d * ∑ m ∈ (Icc 1 (R/d)).filter (Nat.Coprime · d),sf g m := by
  simp_rw [convolution]
  rw [hyperbola (fun d m => if m.Coprime d then sf f d*sf g m else 0)]
  apply sum_congr rfl; intro d _
  rw [←sum_filter,mul_sum]
private lemma sf_mu {q:ℕ} (hq:Squarefree q) : (moebius q:ℝ) = ∏ p ∈ q.primeFactors,(-1:ℝ) := by
  have H := isMultiplicative_moebius.prod_primeFactors hq
  have eq := congrArg (fun z : ℤ => (z:ℝ)) H.symm
  rw [Int.cast_prod] at eq
  exact eq.trans (prod_congr rfl (fun p hp => by simp [moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]))
private lemma phi {q:ℕ} (hq:Squarefree q) : (q.totient:ℝ) = ∏ p ∈ q.primeFactors,((p:ℝ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hq,Nat.div_self hq.ne_zero.bot_lt,one_mul,Nat.cast_prod]
  exact prod_congr rfl (fun p hp => by rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp),Nat.cast_one])
private lemma natprod {q:ℕ} (hq : Squarefree q) : (q:ℝ)=∏ p ∈ q.primeFactors,(p:ℝ) := by
  rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq]
private lemma all_bad {q n : ℕ} (hq : Squarefree q) : (∀ p ∈ q.primeFactors, ¬p ∣ n) ↔ q.Coprime n := by
  conv_rhs => rw [←Nat.prod_primeFactors_of_squarefree hq,Nat.coprime_prod_left_iff]
  exact forall₂_congr fun p hp => (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.symm
private lemma all_good {q n : ℕ} (hq : Squarefree q) : (∀ p ∈ q.primeFactors,p ∣ n) ↔ q ∣ n := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp
  calc
    _ ↔ q.primeFactors ⊆ n.primeFactors := ⟨fun h p hp => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,h p hp,hn⟩,fun h p hp => Nat.dvd_of_mem_primeFactors (h hp)⟩
    _ ↔ _ := by rw [←Nat.prod_primeFactors_dvd_iff hn,Nat.prod_primeFactors_of_squarefree hq]
end WangSquarefree
open Finset
namespace WangOddEuler
private noncomputable def w (p : ℕ) : ℝ := 1/((p:ℝ)-1)^2
private noncomputable def v (k : ℕ) : ℝ := 1/(4*(k:ℝ)^2)
private lemma product_bound (K : ℕ) : (∏ k ∈ Icc 1 K,(1+v k)) ≤ 3/2 := by
  let A := fun K : ℕ => ∏ k ∈ Icc 1 K,(1+v k)
  have v0 (k : ℕ) : 0 ≤ v k := by unfold v; positivity
  have A0 (k) : 0 ≤ A k := prod_nonneg fun j _ => by linarith [v0 j]
  have H (k : ℕ) (hk : 2≤k) : A k*(1+1/(4*(k:ℝ))) ≤ 3/2 := by
    induction k,hk using Nat.le_induction with
    | base => norm_num [A,v,show Icc 1 2 = {1,2} by decide]
    | succ k hk ih =>
      have hp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
      have hfac : (1+v (k+1))*(1+1/(4*((k:ℝ)+1))) ≤ 1+1/(4*(k:ℝ)) := by
        dsimp only [v]
        push_cast
        field_simp
        nlinarith only [hp]
      have eq : A (k+1) = A k*(1+v (k+1)) := prod_Icc_succ_top (by omega : 1≤k+1) _
      rw [eq,Nat.cast_add_one,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hfac (A0 k)).trans ih
  by_cases h : 2≤K
  · exact (le_mul_of_one_le_right (A0 K) (le_add_of_nonneg_right (by positivity : 0≤1/(4*(K:ℝ))))).trans (H K h)
  · interval_cases K <;> norm_num [v]
private lemma primeProduct (P : Finset ℕ) (R : ℕ) (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2 ∧ p≤R) :
    ∏ p ∈ P,(1+w p) ≤ 3/2 := by
  classical
  have oddForm (p) (hp:p∈P) : p=2*(p/2)+1 := by
    obtain ⟨k,hk⟩ := (hP p hp).1.odd_of_ne_two (hP p hp).2.1
    omega
  have hmap : image (fun p : ℕ => p/2) P ⊆ Icc 1 R := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have hl := (hP p hp).1.two_le
    exact mem_Icc.mpr ⟨by omega,(Nat.div_le_self ..).trans (hP p hp).2.2⟩
  apply le_trans ?_ (product_bound R)
  apply prod_le_prod_of_injOn₀ (fun p:ℕ => p/2) (fun p hp q hq eq => by
    have := oddForm p hp; have := oddForm q hq; dsimp only at eq; omega) hmap
  · intro p hp
    have eq : (p:ℝ)=2*((p/2:ℕ):ℝ)+1 := by exact_mod_cast oddForm p hp
    dsimp only [w,v]
    apply le_of_eq
    conv_lhs => rw [eq]
    ring
  · intro p _; unfold w; positivity
  · intro k _ _; dsimp only [v]; linarith [show 0 ≤ 1/(4*(k:ℝ)^2) by positivity]
end WangOddEuler
namespace WangSingular
open WangSquarefree WangOddEuler Finset ArithmeticFunction
private noncomputable def good (n p : ℕ) : ℝ := if p ∣ n then 1/((p:ℝ)-1) else 0
private noncomputable def bad (n p : ℕ) : ℝ := if ¬ p ∣ n then -w p else 0
private noncomputable def aa (n p : ℕ) : ℝ := if ¬p ∣ n then -(p:ℝ)/((p:ℝ)-1)^2 else 0
private noncomputable def bb (p : ℕ) : ℝ := 1/((p:ℝ)-1)
private noncomputable def ram (q n : ℕ) : ℝ := ∑ d ∈ (q.gcd n).divisors,(d:ℝ)*(moebius (q/d):ℝ)
private lemma termEq {n p : ℕ} (hp : p.Prime) : aa n p+bb p = good n p + bad n p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hne : (p:ℝ)-1 ≠ 0 := by linarith
  by_cases h : p ∣ n <;> simp [aa,bb,good,bad,w,h] <;> field_simp <;> ring
private lemma aaTerm (d n : ℕ) :
    sf (aa n) d = if d.Coprime n then (d:ℝ)*(moebius d:ℝ)/(d.totient:ℝ)^2 else 0 := by
  by_cases h : Squarefree d
  · rw [sf,if_pos h]
    dsimp only [aa]
    rw [prod_ite_zero,if_congr (all_bad h) rfl rfl]
    split_ifs
    · rw [sf_mu h,phi h,natprod h,←prod_mul_distrib,←prod_pow,←prod_div_distrib]
      exact prod_congr rfl (fun _ _ => by ring)
    · rfl
  · simp [sf,h,moebius_eq_zero_of_not_squarefree h]
private lemma bbTerm (d : ℕ) : sf bb d=(moebius d:ℝ)^2/(d.totient:ℝ) := by
  by_cases h : Squarefree d
  · have hm : (moebius d:ℝ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree h
    rw [hm,sf,if_pos h,phi h]
    simp [bb,one_div,prod_inv_distrib]
  · simp [sf,h,moebius_eq_zero_of_not_squarefree h]
private lemma muTerm (d : ℕ) : sf (fun _ => -1) d = (moebius d:ℝ) := by
  by_cases h : Squarefree d
  · exact (if_pos h).trans (sf_mu h).symm
  · simp [sf,h,moebius_eq_zero_of_not_squarefree h]
private lemma ramEq (q n : ℕ) (hq : Squarefree q) :
    ram q n = ∏ p ∈ q.primeFactors,((if p ∣ n then (p:ℝ) else 0) + (-1)) := by
  let f : ℕ → ℝ := fun p => if p ∣ n then (p:ℝ) else 0
  have hf (d) (hd : Squarefree d) : sf f d=if d ∣ n then (d:ℝ) else 0 := by
    rw [sf,if_pos hd]
    dsimp only [f]
    rw [prod_ite_zero,if_congr (all_good hd) rfl rfl]
    split_ifs
    · exact (natprod hd).symm
    · rfl
  have eq : (q.gcd n).divisors=q.divisors.filter (· ∣ n) := by
    ext d
    simp only [Nat.mem_divisors,mem_filter,Nat.gcd_ne_zero_left hq.ne_zero,hq.ne_zero,ne_eq,not_false_eq_true,and_true,Nat.dvd_gcd_iff]
  have H := convolution f (fun _ => -1) q
  rw [sf,if_pos hq] at H
  rw [H,ram,eq,sum_filter]
  apply sum_congr rfl
  intro d hd
  have id := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have ⟨hc,hs,_⟩ := Nat.squarefree_mul_iff.mp (id.symm ▸ hq : Squarefree (d*(q/d)))
  rw [if_pos (Nat.Coprime.symm hc),muTerm,hf d hs]
  split_ifs <;> simp
private lemma spectralTerm (q n : ℕ) :
    sf (fun p => good n p+bad n p) q = (moebius q:ℝ)^2 * ram q n / (q.totient:ℝ)^2 := by
  by_cases h : Squarefree q
  · have hm : (moebius q:ℝ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree h
    rw [hm,one_mul,ramEq q n h,phi h,←prod_pow,←prod_div_distrib,sf,if_pos h]
    apply prod_congr rfl; intro p hp
    have h2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hz : (p:ℝ)-1≠0 := by linarith
    by_cases h : p ∣ n <;> simp [good,bad,w,h] <;> field_simp <;> ring
  · simp [sf,h,moebius_eq_zero_of_not_squarefree h]
end WangSingular
namespace WangSingular
open WangSquarefree WangOddEuler Finset
private lemma badMass (N n : ℕ) (he : Even n) : ∑ d ∈ Icc 1 N,|sf (bad n) d| ≤ 3/2 := by
  classical
  let J := Icc 1 N
  let P := J.filter (fun p => p.Prime ∧ ¬p ∣ n)
  let A := J.filter (fun d => Squarefree d ∧ d.Coprime n)
  have w0 (p) : 0 ≤ w p := by unfold w; positivity
  have eq (d : ℕ) : |sf (bad n) d| = if Squarefree d ∧ d.Coprime n then ∏ p ∈ d.primeFactors,w p else 0 := by
    by_cases h : Squarefree d
    · rw [sf,if_pos h]
      dsimp only [bad]
      rw [prod_ite_zero,if_congr (all_bad h) rfl rfl]
      by_cases hc : d.Coprime n
      · rw [if_pos hc,if_pos ⟨h,hc⟩,abs_prod]
        exact prod_congr rfl fun p _ => by rw [abs_neg,abs_of_nonneg (w0 p)]
      · simp [h,hc]
    · simp [sf,h]
  simp_rw [eq]
  rw [←sum_filter]
  change ∑ d ∈ A,(∏ p ∈ d.primeFactors,w p) ≤ _
  have inj : Set.InjOn Nat.primeFactors A := by
    intro d hd m hm e
    have ed := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.1
    have em := Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2.1
    simpa [ed,em] using congrArg (fun S : Finset ℕ => ∏ p ∈ S,p) e
  have hmap : A.image Nat.primeFactors ⊆ P.powerset := by
    intro s hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    obtain ⟨hI,hs,hc⟩ := mem_filter.mp hd
    apply mem_powerset.mpr
    intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hp,
      (Nat.le_of_dvd (mem_Icc.mp hI).1 (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp hI).2⟩,
      Nat.prime_of_mem_primeFactors hp,(all_bad hs).mpr hc p hp⟩
  calc
    _ ≤ ∑ S ∈ P.powerset,∏ p ∈ S,w p := sum_le_sum_of_injOn Nat.primeFactors inj hmap
      (fun _ _ => le_rfl) (fun S _ _ => prod_nonneg fun p _ => w0 p)
    _ = ∏ p ∈ P,(1+w p) := (prod_one_add P).symm
    _ ≤ _ := primeProduct P N fun p hp => by
      obtain ⟨hI,hpr,hbad⟩ := mem_filter.mp hp
      exact ⟨hpr,fun h => hbad (h ▸ even_iff_two_dvd.mp he),(mem_Icc.mp hI).2⟩
private lemma badPrefix (n d M : ℕ) (hm : 1≤M) (he : Even n) :
    1/2 ≤ ∑ j ∈ (Icc 1 M).filter (Nat.Coprime · d),sf (bad n) j := by
  let A := (Icc 1 M).filter (Nat.Coprime · d)
  have h1 : 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hm⟩,Nat.coprime_one_left _⟩
  have hsum : ∑ j ∈ A,|sf (bad n) j| ≤ 3/2 := (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    (fun _ _ _ => abs_nonneg _)).trans (badMass M n he)
  have hpos (j) : 0 ≤ |sf (bad n) j|+sf (bad n) j := by linarith [neg_abs_le (sf (bad n) j)]
  have hh := single_le_sum (f:=fun j => |sf (bad n) j| + sf (bad n) j) (fun j (_:j∈A) => hpos j) h1
  rw [sum_add_distrib,sf_one,abs_one] at hh
  change 1/2 ≤ ∑ j ∈ A,_
  linarith
private lemma positive (R n : ℕ) (hR : 0<R) (he : Even n) :
    1 ≤ ∑ q ∈ Icc 1 R,sf (fun p => good n p+bad n p) q := by
  classical
  by_cases hR1 : R=1
  · simp [hR1,sf_one]
  rw [summed]
  let B := fun d : ℕ => ∑ j ∈ (Icc 1 (R/d)).filter (Nat.Coprime · d),sf (bad n) j
  have low (d) (hd : d ∈ Icc 1 R) : 1/2 ≤ B d := badPrefix n d (R/d)
    (Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1) he
  have good0 (d) : 0 ≤ sf (good n) d := by
    dsimp only [sf]
    split_ifs
    · apply prod_nonneg; intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hz : 0≤(p:ℝ)-1 := by linarith
      dsimp only [good]; split_ifs <;> positivity
    · rfl
  have two : sf (good n) 2 = 1 := by rw [sf_prime _ Nat.prime_two]; norm_num [good,even_iff_two_dvd.mp he]
  have oneI : 1 ∈ Icc 1 R := mem_Icc.mpr ⟨le_rfl,hR⟩
  have twoI : 2 ∈ Icc 1 R := mem_Icc.mpr ⟨by decide,by omega⟩
  have sub : ({1,2}:Finset ℕ) ⊆ Icc 1 R := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro oneI twoI
  change 1 ≤ ∑ d ∈ Icc 1 R,sf (good n) d * B d
  apply le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun d hd _ => mul_nonneg (good0 d) (by linarith [low d hd])))
  rw [sum_insert (by decide : (1:ℕ) ∉ {2}),sum_singleton,sf_one,two,one_mul,one_mul]
  linarith [low 1 oneI,low 2 twoI]
end WangSingular
open Finset ArithmeticFunction WangSquarefree WangSingular
theorem Conjectures.Goldbach.AlpogeWangComparisonEvenSingularFloor : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    let weight := fun (R d : ℕ) =>
      (d : ℂ)*(ArithmeticFunction.moebius d : ℂ)/(d.totient : ℂ) *
        ∑ m ∈ (Finset.Icc 1 (R/d)).filter (Nat.Coprime · d),
          (ArithmeticFunction.moebius m : ℂ)^2/(m.totient : ℂ)
    let singular := fun (R n : ℕ) =>
      ∑ d ∈ (Finset.Icc 1 R).filter (Nat.Coprime · n),
        weight R d / (d.totient : ℂ)
    ∀ (R n : ℕ), 0 < R → Even n →
      singular R n = (∑ q ∈ Finset.Icc 1 R,
        (ArithmeticFunction.moebius q : ℂ)^2 *
          c q (n : ℤ) / (q.totient : ℂ)^2) ∧
        1 ≤ (singular R n).re) := by
  classical
  intro e c g u weight singular R n hR hn
  let T := ∑ q ∈ Icc 1 R,sf (fun p => good n p+bad n p) q
  have wid : T = ∑ d ∈ (Icc 1 R).filter (Nat.Coprime · n),
      ((d:ℝ)*(moebius d:ℝ)/(d.totient:ℝ)^2) *
        ∑ m ∈ (Icc 1 (R/d)).filter (Nat.Coprime · d),(moebius m:ℝ)^2/(m.totient:ℝ) := by
    calc
      _ = ∑ q ∈ Icc 1 R,sf (fun p => aa n p+bb p) q := by
        apply sum_congr rfl; intro q _
        by_cases hq : Squarefree q
        · simp only [sf,hq,ite_true]
          exact prod_congr rfl fun p hp => (termEq (n:=n) (Nat.prime_of_mem_primeFactors hp)).symm
        · simp [sf,hq]
      _ = _ := by rw [summed,sum_filter]; simp only [aaTerm,bbTerm,ite_mul,zero_mul]
  have cid : (T:ℂ)=singular R n := by
    rw [wid]
    push_cast
    apply sum_congr rfl; intro d hd
    dsimp only [weight]
    ring
  have sid : (T:ℂ) = ∑ q ∈ Icc 1 R,(moebius q:ℂ)^2 * c q (n:ℤ)/(q.totient:ℂ)^2 := by
    dsimp only [T]
    rw [Complex.ofReal_sum]
    apply sum_congr rfl; intro q _
    rw [spectralTerm]
    dsimp only [ram,c]
    push_cast
    rfl
  refine ⟨cid.symm.trans sid,?_⟩
  rw [←cid,Complex.ofReal_re]
  exact positive R n hR hn
