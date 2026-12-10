import Mathlib
open Finset MeasureTheory AddCircle
open scoped ComplexConjugate
namespace WangIntegerSpectrum
private noncomputable def wave (n : ℤ) (x : ℝ) : ℂ := fourier n (x : AddCircle (1:ℝ))
private lemma waveExplicit (n : ℤ) (x : ℝ) :
    wave n x = Complex.exp (((2*Real.pi*((n:ℝ)*x):ℝ):ℂ)*Complex.I) := by
  rw [wave,fourier_coe_apply]
  congr 1
  push_cast
  ring
private lemma cw (n : ℤ) : Continuous (wave n) := by
  simp_rw [show wave n = fun x => _ from funext (waveExplicit n)]
  fun_prop
private lemma nw (n : ℤ) (x : ℝ) : ‖wave n x‖ = 1 := by
  rw [waveExplicit,Complex.norm_exp]
  simp [Complex.mul_re]
private lemma wadd (n m : ℤ) (x : ℝ) : wave (n+m) x = wave n x * wave m x := fourier_add ..
private lemma wneg (n : ℤ) (x : ℝ) : wave (-n) x = conj (wave n x) := fourier_neg
private lemma waveSum {ι : Type*} (I : Finset ι) (t : ι → ℤ) (x : ℝ) :
    wave (∑ i ∈ I,t i) x = ∏ i ∈ I,wave (t i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [wave,fourier_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,wadd,ih]
private lemma intWave (n : ℤ) : (∫ x in Set.Icc (0:ℝ) 1,wave n x) = if n=0 then 1 else 0 := by
  have hh := congrFun (fourierCoeff_fourier (T:=(1:ℝ)) n) 0
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at hh
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  simpa [wave,Pi.single_apply,eq_comm,fourier_zero, -fourier_apply] using hh
private noncomputable def poly {ι : Type*} (I : Finset ι) (a : ι → ℂ) (n : ι → ℤ) (x : ℝ) :=
  ∑ i ∈ I,a i*wave (n i) x
private lemma pair {ι κ : Type*} (I : Finset ι) (J : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    (n : ι → ℤ) (m : κ → ℤ) :
    (∫ x in Set.Icc (0:ℝ) 1,poly I a n x*conj (poly J b m x)) =
      ∑ i ∈ I,∑ j ∈ J,if n i=m j then a i*conj (b j) else 0 := by
  classical
  let term := fun i j x => (a i*conj (b j))*wave (n i-m j) x
  have ct (i j) : Continuous (term i j) := continuous_const.mul (cw _)
  have eq (x) : poly I a n x*conj (poly J b m x) = ∑ i ∈ I,∑ j ∈ J,term i j x := by
    dsimp only [poly]
    rw [map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [term,map_mul,sub_eq_add_neg,wadd,wneg]
    ring
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => (continuous_finsetSum _ (fun j _ => ct i j)).integrableOn_Icc)]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (ct i j).integrableOn_Icc)]
  apply sum_congr rfl
  intro j _
  dsimp only [term]
  rw [integral_const_mul,intWave]
  by_cases h : n i=m j <;> simp [h,sub_eq_zero]
end WangIntegerSpectrum
open Finset
namespace WangLogWallCount
private noncomputable def band (X y : ℕ) (c b h : ℝ) := (Icc 1 X).filter (fun n =>
  y ∣ n ∧ |b-c*Real.log (n:ℝ)| ≤ h)
private lemma bandCount (X y : ℕ) (a c b h : ℝ) (hy : 0 < y) (ha : 0 < a) (hc : a ≤ c) (hh : 0 ≤ h) :
    ((band X y c b h).card:ℝ) ≤ 1 + (2*h*(X:ℝ)/a)/(y:ℝ) := by
  classical
  let B := band X y c b h
  rcases B.eq_empty_or_nonempty with he|hne
  · change (B.card:ℝ) ≤ _
    rw [he]; simp; positivity
  let p := B.min' hne
  let q := B.max' hne
  have hp : p ∈ B := B.min'_mem hne
  have hq : q ∈ B := B.max'_mem hne
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hq
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp'.1).1
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq'.1).1
  have hqX : (q:ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hq'.1).2
  have hpq : p ≤ q := B.min'_le _ hq
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have diff0 : 0 ≤ Real.log q-Real.log p := sub_nonneg.mpr (Real.log_le_log hp0 (by exact_mod_cast hpq))
  have lg : (q:ℝ)-(p:ℝ) ≤ (X:ℝ)*(Real.log q-Real.log p) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    rw [Real.log_div hp0.ne' hq0.ne'] at hlog
    have hh' := mul_le_mul_of_nonneg_right hlog hq0.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hq0.ne',one_mul] at hh'
    nlinarith only [hh',mul_nonneg (sub_nonneg.mpr hqX) diff0]
  have logwidth : a*(Real.log q-Real.log p) ≤ 2*h := by
    nlinarith only [(abs_le.mp hp'.2.2).2,(abs_le.mp hq'.2.2).1,
      mul_nonneg (sub_nonneg.mpr hc) diff0]
  have diameter : (q:ℝ)-(p:ℝ) ≤ 2*h*X/a := (le_div_iff₀ ha).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right lg ha.le,
      mul_le_mul_of_nonneg_right logwidth (Nat.cast_nonneg (α:=ℝ) X)])
  have count : B.card ≤ (Icc (p/y) (q/y)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/y)
    · intro n hn
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (B.min'_le _ hn),Nat.div_le_div_right (B.le_max' _ hn)⟩
    · intro n hn m hm eq
      have en := Nat.div_mul_cancel (mem_filter.mp hn).2.1
      have em := Nat.div_mul_cancel (mem_filter.mp hm).2.1
      exact en.symm.trans ((congrArg (·*y) eq).trans em)
  rw [Nat.card_Icc] at count
  have md : p/y ≤ q/y := Nat.div_le_div_right hpq
  have hcount := Nat.mul_le_mul_right y (show B.card+p/y ≤ q/y+1 by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.div_mul_cancel hp'.2.1,Nat.div_mul_cancel hq'.2.1,one_mul] at hcount
  have hreal : (B.card:ℝ)*y+p ≤ (q:ℝ)+y := by exact_mod_cast hcount
  change (B.card:ℝ) ≤ _
  rw [←sub_le_iff_le_add'] 
  apply (le_div_iff₀ hy').2
  linarith only [hreal,diameter]
end WangLogWallCount
open WangLogWallCount
private theorem localWallCount : (by
  classical
  exact
    let wallHit := fun (X : ℕ) (a h : ℝ)
        (walls cutoffs : Finset ℝ) (n : ℕ) =>
      (∃ b ∈ cutoffs, |Real.log ((n : ℝ)/(X : ℝ))-b| ≤ h) ∨
      (∃ c ∈ walls, a ≤ c ∧ c ≤ 1-a ∧
        ∃ d ∈ n.divisors, |Real.log (d : ℝ)-c*Real.log (n : ℝ)| ≤ h)
    let exceptional := fun (X : ℕ) (a h : ℝ) (walls cutoffs : Finset ℝ) =>
      ((Finset.Icc 1 X).filter (fun (n : ℕ) =>
        (X : ℝ)/4 ≤ (n : ℝ) ∧ wallHit X a h walls cutoffs n))
    ∀ a : ℝ, 0 < a → a ≤ 1/2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : ℕ) (h : ℝ) (walls cutoffs : Finset ℝ),
          4 ≤ X → 0 ≤ h → h ≤ a →
          ((exceptional X a h walls cutoffs).card : ℝ) ≤
            C*((walls.card : ℝ)+(cutoffs.card : ℝ))*
              (h*(X : ℝ)*(1+Real.log (X : ℝ))+Real.sqrt (X : ℝ))) := by
  classical
  intro wallHit exceptional a ha ha2
  refine ⟨2+4/a,by positivity,?_⟩
  intro X h walls cuts hX hh hha
  let D := Icc 1 (Nat.sqrt X)
  let Q := 2*h*(X:ℝ)/a
  let L := 1+Real.log (X:ℝ)
  let V := h*(X:ℝ)*L+Real.sqrt X
  let K := 2+4/a
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < (X:ℝ) := zero_lt_one.trans_le hx1
  have hlog := Real.log_nonneg hx1
  have hroot : 1 ≤ Real.sqrt X := (Real.one_le_sqrt).2 hx1
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hsum : (∑ y ∈ D,(y:ℝ)⁻¹) ≤ L := calc
    _ ≤ ∑ y ∈ Icc 1 X,(y:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_Icc.mpr ⟨(mem_Icc.mp hy).1,(mem_Icc.mp hy).2.trans (Nat.sqrt_le_self X)⟩)
      (fun _ _ _ => by positivity)
    _ ≤ L := by simpa only [L,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
  let bands := fun c => D.biUnion (fun y => band X y c (Real.log y) h)
  have bandsize (c) (hc : a ≤ c) : ((bands c).card:ℝ) ≤ Real.sqrt X+Q*L := calc
    _ ≤ ∑ y ∈ D,((band X y c (Real.log y) h).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ y ∈ D,(1+Q/(y:ℝ)) := sum_le_sum fun y hy => bandCount X y a c (Real.log y) h (mem_Icc.mp hy).1 ha hc hh
    _ = (Nat.sqrt X:ℝ)+Q*∑ y ∈ D,(y:ℝ)⁻¹ := by rw [sum_add_distrib,mul_sum]; simp [D,div_eq_mul_inv,Nat.card_Icc]
    _ ≤ _ := add_le_add Real.nat_sqrt_le_real_sqrt (mul_le_mul_of_nonneg_left hsum hQ)
  have budget : 2*(Real.sqrt X+Q*L) ≤ K*V := by
    dsimp only [K,V,Q]
    simp only [div_eq_mul_inv]
    nlinarith only [mul_nonneg (inv_nonneg.mpr ha.le) (Real.sqrt_nonneg (X:ℝ)),
      mul_nonneg (mul_nonneg hh hx.le) (zero_le_one.trans hL)]
  let wall := fun c => if a ≤ c ∧ c ≤ 1-a then bands c ∪ bands (1-c) else ∅
  have wallsize (c) : ((wall c).card:ℝ) ≤ K*V := by
    have hv : 0 ≤ V := by dsimp only [V]; positivity
    dsimp only [wall]
    split_ifs with hc
    · have hU : (((bands c ∪ bands (1-c)).card):ℝ) ≤ ((bands c).card:ℝ)+(bands (1-c)).card := by exact_mod_cast card_union_le ..
      have h' := hU.trans (add_le_add (bandsize c hc.1) (bandsize (1-c) (by linarith [hc.2])))
      exact h'.trans (by linarith only [budget])
    · simpa using mul_nonneg (show 0 ≤ K by dsimp only [K]; positivity) hv
  let cut := fun b => band X 1 1 (Real.log X+b) h
  have cutsize (b) : ((cut b).card:ℝ) ≤ K*V := by
    have entry := bandCount X 1 a 1 (Real.log X+b) h (by decide) ha (by linarith) hh
    have ql := mul_le_mul_of_nonneg_left hL hQ
    calc
      _ ≤ 1+Q := by simpa only [cut,Nat.cast_one,div_one,Q] using entry
      _ ≤ 2*(Real.sqrt X+Q*L) := by nlinarith only [hroot,ql,hQ]
      _ ≤ _ := budget
  have incl : exceptional X a h walls cuts ⊆ (walls.biUnion wall) ∪ (cuts.biUnion cut) := by
    intro n hn
    obtain ⟨hn,_,hcut|hwall⟩ := mem_filter.mp hn
    · obtain ⟨b,hb,he⟩ := hcut
      refine mem_union_right _ (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hn,one_dvd _,?_⟩⟩)
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      rw [Real.log_div hn'.ne' hx.ne'] at he
      rw [one_mul,show Real.log X+b-Real.log n = -(Real.log n-Real.log X-b) by ring,abs_neg]
      exact he
    · obtain ⟨c,hc,ca,cb,d,hd,he⟩ := hwall
      have hnpos : 0 < n := (mem_Icc.mp hn).1
      obtain ⟨e,hde⟩ := Nat.mem_divisors.mp hd |>.1
      have dp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hnpos
      have ep : 0 < e := by
        by_contra! hn'
        have he0 : e=0 := by omega
        rw [he0,mul_zero] at hde
        omega
      have hs := Nat.sqrt_le_sqrt (mem_Icc.mp hn).2
      refine mem_union_left _ (mem_biUnion.mpr ⟨c,hc,?_⟩)
      dsimp only [wall]; rw [if_pos ⟨ca,cb⟩]
      rcases Nat.le_sqrt_of_eq_mul hde with h|h
      · exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dp,h.trans hs⟩,
          mem_filter.mpr ⟨hn,(Nat.mem_divisors.mp hd).1,he⟩⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨e,mem_Icc.mpr ⟨ep,h.trans hs⟩,
          mem_filter.mpr ⟨hn,⟨d,hde.trans (Nat.mul_comm ..)⟩,?_⟩⟩)
        have hl : Real.log n = Real.log d+Real.log e := by
          rw [hde,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
        rw [show Real.log e-(1-c)*Real.log n = -(Real.log d-c*Real.log n) by linarith [hl],abs_neg]
        exact he
  have cnt (s : Finset ℝ) (t : ℝ → Finset ℕ) (ht : ∀ i, ((t i).card:ℝ) ≤ K*V) :
      ((s.biUnion t).card:ℝ) ≤ (s.card:ℝ)*(K*V) := calc
    _ ≤ ∑ i ∈ s,((t i).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ s,K*V := sum_le_sum fun i _ => ht i
    _ = _ := by simp
  calc
    _ ≤ ((((walls.biUnion wall) ∪ (cuts.biUnion cut)).card):ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ((walls.biUnion wall).card:ℝ)+((cuts.biUnion cut).card:ℝ) := by exact_mod_cast card_union_le ..
    _ ≤ (walls.card:ℝ)*(K*V)+(cuts.card:ℝ)*(K*V) := add_le_add (cnt _ _ wallsize) (cnt _ _ cutsize)
    _ = _ := by dsimp only [K,V,L]; ring

namespace WangLabelCount
open Finset
private theorem subpower (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ B*(n:ℝ)^δ := by
  classical
  let r := (2:ℝ)^δ
  let c := 1+1/(r-1)
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hd
  have hden : 0 < r-1 := sub_pos.mpr hr
  have hc : 1 ≤ c := by dsimp only [c]; linarith [one_div_pos.mpr hden]
  have hg : 1 ≤ c*(r-1) := by dsimp only [c]; rw [add_mul,one_div_mul_cancel hden.ne',one_mul]; linarith
  have exponent (e : ℕ) : (e:ℝ)+1 ≤ c*r^e := by
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      have hinc := mul_le_mul hg (one_le_pow₀ hr.le : (1:ℝ)≤r^e) zero_le_one (zero_le_one.trans hg)
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [ih,hinc]
  obtain ⟨L,hL⟩ := exists_nat_ge ((2:ℝ)^(1/δ))
  let fac := fun p : ℕ => if p < L then c else 1
  refine ⟨c^L,one_le_pow₀ hc,?_⟩
  intro n hn
  have localBound (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p:ℕ):ℝ)+1 ≤ fac p * (((p:ℝ)^δ)^(n.factorization p)) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hl : p<L
    · rw [show fac p=c from if_pos hl]
      exact (exponent _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hp2 hd.le) _) (zero_le_one.trans hc))
    · have hpL : (L:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
      have h2 : (2:ℝ) ≤ (p:ℝ)^δ := calc
        _ = ((2:ℝ)^(1/δ))^δ := by rw [←Real.rpow_mul (by norm_num),one_div_mul_cancel hd.ne',Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (hL.trans hpL) hd.le
      rw [show fac p=1 from if_neg hl,one_mul]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h2 _)
      exact_mod_cast (Nat.lt_two_pow_self : n.factorization p < 2^(n.factorization p))
  have prodC : (∏ p ∈ n.primeFactors,fac p) ≤ c^L := by
    dsimp only [fac]
    rw [←Finset.prod_filter]
    simp only [prod_const]
    apply pow_le_pow_right₀ hc
    exact (card_le_card (show (n.primeFactors.filter (· < L)) ⊆ range L from fun p hp =>
      mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  have prodP : (∏ p ∈ n.primeFactors,((p:ℝ)^δ)^(n.factorization p)) = (n:ℝ)^δ := by
    have each (p : ℕ) : ((p:ℝ)^δ)^(n.factorization p) = (((p:ℝ)^(n.factorization p))^δ) := by
      rw [←Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity)]
    simp_rw [each]
    rw [Real.finsetProd_rpow n.primeFactors (fun p => (p:ℝ)^n.factorization p) (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) δ]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [Nat.card_divisors hn.ne']
  push_cast
  calc
    _ ≤ ∏ p ∈ n.primeFactors,(fac p*((p:ℝ)^δ)^(n.factorization p)) :=
      prod_le_prod₀ (fun _ _ => by positivity) localBound
    _ = _ := prod_mul_distrib
    _ ≤ _ := by rw [prodP]; exact mul_le_mul_of_nonneg_right prodC (by positivity)
end WangLabelCount
open WangIntegerSpectrum WangLabelCount
theorem Conjectures.Goldbach.AlpogeWangComparisonPrefixUniformWallSmoothing : (by
  classical
  exact
    let wallHit := fun (X : ℕ) (a h : ℝ)
        (walls cutoffs : Finset ℝ) (n : ℕ) =>
      (∃ b ∈ cutoffs, |Real.log ((n : ℝ)/(X : ℝ))-b| ≤ h) ∨
      (∃ c ∈ walls, a ≤ c ∧ c ≤ 1-a ∧
        ∃ d ∈ n.divisors, |Real.log (d : ℝ)-c*Real.log (n : ℝ)| ≤ h)
    let exceptional := fun (X : ℕ) (a h : ℝ) (walls cutoffs : Finset ℝ) =>
      ((Finset.Icc 1 X).filter (fun (n : ℕ) =>
        (X : ℝ)/4 ≤ (n : ℝ) ∧ wallHit X a h walls cutoffs n))
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let labels := fun (k n : ℕ) =>
      (Fintype.piFinset (fun _ : Fin k => n.divisors)).filter
        (fun x => (∏ i, x i)=n)
    ∀ (a ε : ℝ), 0 < a → a ≤ 1/2 → 0 < ε → ∀ k : ℕ,
      ∃ C : ℝ, 0 < C ∧
        ∀ (X Q : ℕ) (h M : ℝ) (walls cutoffs : Finset ℝ)
          (tag : (Fin k → ℕ) → ℕ) (hard smooth : ℕ → (Fin k → ℕ) → ℂ),
          4 ≤ X → 0 ≤ h → h ≤ a → 0 ≤ M →
          (∀ n ∈ Finset.Icc 1 X, ∀ v ∈ labels k n, ‖hard n v-smooth n v‖ ≤ M) →
          (∀ n ∈ Finset.Icc 1 X, ∀ v ∈ labels k n,
            (tag v ∉ Finset.Icc 1 Q ∨ n ∉ exceptional X a h walls cutoffs) →
            hard n v=smooth n v) →
          let T := fun α : ℝ => ∑ q ∈ Finset.Icc 1 Q,
            ∑ n ∈ Finset.Icc 1 X, ∑ v ∈ (labels k n).filter (fun v => tag v=q),
              (hard n v-smooth n v)*e ((n : ℝ)*α)
          (∫ α in Set.Icc (0 : ℝ) 1, ‖T α‖^2) ≤
            C*M^2*((walls.card : ℝ)+(cutoffs.card : ℝ))*(X : ℝ)^ε*
              (h*(X : ℝ)*(1+Real.log (X : ℝ))+Real.sqrt (X : ℝ))) := by
  classical
  intro wallHit exceptional e labels a ε ha ha2 he k
  obtain ⟨C,hC,hwall⟩ := localWallCount a ha ha2
  let δ := ε/(2*(k:ℝ)+1)
  have hd : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨B,hB,bd⟩ := subpower δ hd
  let K := B^(2*k)
  have hK : 0 < K := pow_pos (zero_lt_one.trans_le hB) _
  refine ⟨K*C,mul_pos hK hC,?_⟩
  intro X Q h M walls cuts tag hard smooth hX hh ht hM hsize hagree T
  let J := Icc 1 X
  let E := exceptional X a h walls cuts
  let diff := fun n v => hard n v-smooth n v
  let coeff := fun n => ∑ v ∈ labels k n,diff n v
  let D := Set.Icc (0:ℝ) 1
  have rep (x) : T x = poly J coeff (fun n:ℕ => (n:ℤ)) x := by
    dsimp only [T,poly,J,coeff]
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    simp only [sum_filter]
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro v hv
    have heq : e ((n:ℝ)*x) = wave (n:ℤ) x := by simpa only [Int.cast_natCast] using (waveExplicit (n:ℤ) x).symm
    by_cases hq : tag v ∈ Icc 1 Q
    · simp only [←heq,diff,Finset.sum_ite_eq,hq,ite_true]
    · have z := hagree n hn v hv (Or.inl hq)
      simp [diff,z]
  have outside (n : ℕ) (hn : n ∈ J) (hE : n ∉ E) : coeff n=0 := by
    apply sum_eq_zero
    intro v hv
    exact sub_eq_zero.mpr (hagree n hn v hv (Or.inr hE))
  have parse : (∫ x in D,‖T x‖^2) = ∑ n ∈ J,‖coeff n‖^2 := by
    have hp := pair J J coeff coeff (fun n:ℕ => (n:ℤ)) (fun n:ℕ => (n:ℤ))
    simp_rw [←rep] at hp
    have hn (x) : T x*conj (T x) = ((‖T x‖^2:ℝ):ℂ) := by rw [Complex.mul_conj,Complex.sq_norm]
    simp_rw [hn] at hp
    rw [integral_complex_ofReal] at hp
    have hsum (n) (hn : n ∈ J) : (∑ j ∈ J,if (n:ℤ)=(j:ℤ) then coeff n*conj (coeff j) else 0) =
        ((‖coeff n‖^2:ℝ):ℂ) := by
      simp [hn,Complex.mul_conj,Complex.sq_norm]
    rw [sum_congr rfl hsum,←Complex.ofReal_sum] at hp
    exact_mod_cast hp
  have x1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have expbd : δ*((2*k:ℕ):ℝ) ≤ ε := by
    have eq : δ*(2*(k:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    push_cast
    linarith
  have bound (n : ℕ) (hn : n ∈ J) : ‖coeff n‖^2 ≤ M^2*K*(X:ℝ)^ε := by
    have npos := (mem_Icc.mp hn).1
    have nl : ((labels k n).card:ℝ) ≤ (n.divisors.card:ℝ)^k := by
      have hl : (labels k n).card ≤ (Fintype.piFinset (fun _ : Fin k => n.divisors)).card := card_filter_le ..
      simpa only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow] using
        (show ((labels k n).card:ℝ) ≤ ((Fintype.piFinset (fun _ : Fin k => n.divisors)).card:ℝ) by exact_mod_cast hl)
    have hh : ‖coeff n‖ ≤ (n.divisors.card:ℝ)^k*M := calc
      _ ≤ ∑ v ∈ labels k n,‖diff n v‖ := norm_sum_le ..
      _ ≤ ∑ _v ∈ labels k n,M := sum_le_sum (fun v hv => hsize n hn v hv)
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right nl hM
    have db := (bd n npos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ (X:ℝ) by exact_mod_cast (mem_Icc.mp hn).2) hd.le) (zero_le_one.trans hB))
    calc
      _ ≤ ((n.divisors.card:ℝ)^k*M)^2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = M^2*(n.divisors.card:ℝ)^(2*k) := by rw [mul_pow,←pow_mul,Nat.mul_comm]; ring
      _ ≤ M^2*(B*(X:ℝ)^δ)^(2*k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) db _) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg X)]
        dsimp only [K]
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 expbd) (by positivity)
  have subset : E ⊆ J := filter_subset .. 
  have Ebd := hwall X h walls cuts hX hh ht
  change (E.card:ℝ) ≤ _ at Ebd
  rw [parse]
  calc
    _ = ∑ n ∈ E,‖coeff n‖^2 := (sum_subset subset (fun n hn hE => by simp [outside n hn hE])).symm
    _ ≤ ∑ _n ∈ E,M^2*K*(X:ℝ)^ε := sum_le_sum (fun n hn => bound n (subset hn))
    _ = (E.card:ℝ)*(M^2*K*(X:ℝ)^ε) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right Ebd (by positivity : 0 ≤ M^2*K*(X:ℝ)^ε)).trans_eq (by ring)


