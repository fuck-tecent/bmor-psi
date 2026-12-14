import Mathlib

namespace RationalBilinear
open Finset
open scoped Classical
noncomputable section

private theorem stepFac (q t n : ℕ) : n.factorial ∣ q^n * ∏ i ∈ range n, (t + q*i) := by
  by_cases hz : q^n * (∏ i ∈ range n, (t + q*i)) = 0
  · rw [hz]
    exact dvd_zero _
  apply (Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero n) hz).mp
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hz]
  let k := n.factorial.factorization p
  by_cases he : p ∣ q
  · have hk : k ≤ n := (Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self ..)
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p hk).trans (pow_dvd_pow_of_dvd he n)) _
  have hu : Nat.Coprime q (p^k) := ((hp.coprime_iff_not_dvd.mpr he).symm).pow_right k
  have hpos : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let s := ((q : ZMod (p^k))⁻¹ * (t : ZMod (p^k))).val
  have hs : t ≡ q*s [MOD p^k] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul]
    unfold s
    rw [ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hu),one_mul]
  have hd : p^k ∣ n.factorial :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr le_rfl
  have hm : (∏ i ∈ range n, (t + q*i)) ≡ ∏ i ∈ range n, q*(s+i) [MOD p^k] := by
    apply Nat.ModEq.prod
    intro i _
    rw [mul_add]
    exact hs.add_right _
  rw [prod_mul_distrib,← Nat.ascFactorial_eq_prod_range] at hm
  have hr : p^k ∣ (∏ _i ∈ range n, q) * s.ascFactorial n :=
    dvd_mul_of_dvd_right (hd.trans (Nat.factorial_dvd_ascFactorial s n)) _
  exact dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp (hm.trans hr.modEq_zero_nat)) _

private theorem logfac (n : ℕ) (hn : 0 < n) :
    (n:ℝ) * Real.log n ≤ (n:ℝ) + Real.log n.factorial := by
  have hh : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := Real.pow_div_factorial_le_exp n (Nat.cast_nonneg n) n
  have he := Real.log_le_log (by positivity) ((div_le_iff₀ hh).mp h)
  rw [Real.log_pow,Real.log_mul (Real.exp_pos _).ne' hh.ne',Real.log_exp] at he
  exact he

private theorem logprod (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    Real.log ((P.prod id : ℕ):ℝ) = ∑ p ∈ P, Real.log p := by
  rw [Nat.cast_prod]
  apply Real.log_prod
  intro p h
  exact Nat.cast_ne_zero.mpr (hp p h).ne_zero

private def cap (q N : ℕ) : ℝ := min (4*(1+Real.log q)) (2+Real.log (2*(N:ℝ)))

private theorem capPos {q N : ℕ} (hq : 0<q) (hN : 0<N) : 0 ≤ cap q N := by
  have u : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have v : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hN)
  unfold cap
  exact le_min (by have := Real.log_nonneg u; linarith)
    (by have := Real.log_nonneg (show (1:ℝ) ≤ 2*N by linarith); linarith)

private theorem logBound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (X N q n : ℕ) (hX : 0<X) (hx : X≤N) (hq : 0<q) (hn : 0<n)
    (hc : X ≤ q*n) (hu : P.prod id ≤ (3*X)^n)
    (hv : n.factorial * P.prod id ≤ q^n * (3*X)^n) :
    (∑ p ∈ P, Real.log p) ≤ (n:ℝ) * cap q N := by
  have hT : 0 < P.prod id := prod_pos (fun p h => (hp p h).pos)
  have h : (0:ℝ) < (P.prod id : ℕ) := by exact_mod_cast hT
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hu' : ((P.prod id : ℕ):ℝ) ≤ (3*(X:ℝ))^n := by exact_mod_cast hu
  have hv' : (n.factorial:ℝ) * (P.prod id : ℕ) ≤ (q:ℝ)^n * (3*(X:ℝ))^n := by exact_mod_cast hv
  have hq' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q from hq))
  rw [← logprod P hp,cap,mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine le_min ?_ ?_
  · have hlog := Real.log_le_log (mul_pos hf h) hv'
    rw [Real.log_mul hf.ne' h.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hlog
    have ht := Real.log_le_log (show (0:ℝ) < X by positivity)
       (show (X:ℝ) ≤ q*n by exact_mod_cast hc)
    rw [Real.log_mul (by positivity) (by positivity)] at ht
    have hw : Real.log 3 + Real.log X ≤ 2 + Real.log q + Real.log n := by linarith
    nlinarith only [hlog,logfac n hn,mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_nonneg (Nat.cast_nonneg n) hq', (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hlog := Real.log_le_log h hu'
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hlog
  refine hlog.trans (mul_le_mul_of_nonneg_left (add_le_add h3 ?_) (Nat.cast_nonneg _))
  exact Real.log_le_log (by positivity) (by exact_mod_cast show X ≤ 2*N by omega)

private def InBand (P : Finset ℕ) (X : ℕ) : Prop :=
  ∀ p ∈ P, p.Prime ∧ X < p ∧ p ≤ 2*X

private theorem apMass (P : Finset ℕ) (X N q : ℕ) (hp : InBand P X)
    (hX : 0<X) (hx : X≤N) (hq : 0<q)
    (he : ∀ p ∈ P, ∀ r ∈ P, p ≡ r [MOD q]) :
    (∑ p ∈ P, Real.log p) ≤ ((X:ℝ)/q+1) * cap q N := by
  have hcap := capPos hq (hX.trans_le hx)
  by_cases h : P.Nonempty
  · let n := (X-1)/q+1
    have hn : 0 < n := Nat.succ_pos _
    have hnX : n ≤ X := by have := Nat.div_le_self (X-1) q; unfold n; omega
    have hxq : X ≤ q*n := by
      have hd : X - 1 < n*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
      rw [mul_comm] at hd
      omega
    let t := P.min' h
    obtain ⟨_,ht,ht'⟩ := hp t (min'_mem P h)
    let W := ∏ i ∈ range n, (t + q*i)
    have hw : 0 < W := prod_pos (fun i _ => by omega)
    have hu : W ≤ (3*X)^n := by
      have hle (i : ℕ) (hi : i ∈ range n) : t + q*i ≤ 3*X := by
        have h' : i ≤ (X-1)/q := Nat.le_of_lt_succ (mem_range.mp hi)
        have h'' := (Nat.le_div_iff_mul_le hq).mp h'
        rw [mul_comm] at h''
        omega
      have hy : W ≤ ∏ _i ∈ range n, 3*X := prod_le_prod hle
      simpa only [prod_const,card_range] using hy
    have hdiv : P.prod id ∣ W := by
      have hs : P ⊆ W.primeFactors := by
        intro p hpp
        have hm : t ≤ p := min'_le P p hpp
        obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hm).mp (he t (min'_mem P h) p hpp)
        have hj' : j ∈ range n := by
          apply mem_range.mpr
          apply Nat.lt_succ_of_le
          apply (Nat.le_div_iff_mul_le hq).mpr
          have := (hp p hpp).2.2
          rw [mul_comm]
          omega
        refine Nat.mem_primeFactors.mpr ⟨(hp p hpp).1,?_,hw.ne'⟩
        exact hj.dvd.trans (dvd_prod_of_mem (fun i => t + q*i) hj')
      have hpp : P.prod id ∣ ∏ p ∈ W.primeFactors, p := by
        rw [← prod_sdiff hs]
        exact dvd_mul_left _ _
      exact hpp.trans (Nat.prod_primeFactors_dvd W)
    have hcop : Nat.Coprime (P.prod id) n.factorial :=
      Nat.coprime_prod_left_iff.mpr (fun p hpp =>
        (hp p hpp).1.coprime_factorial_of_lt (hnX.trans_lt (hp p hpp).2.1))
    have hd : n.factorial * P.prod id ∣ q^n * W :=
      hcop.symm.mul_dvd_of_dvd_of_dvd (stepFac q t n) (dvd_mul_of_dvd_right hdiv _)
    have hv := (Nat.le_of_dvd (mul_pos (pow_pos hq n) hw) hd).trans (Nat.mul_le_mul_left _ hu)
    have hh : (n:ℝ) ≤ (X:ℝ)/q + 1 := by
      unfold n
      rw [Nat.cast_add,Nat.cast_one]
      refine add_le_add ?_ le_rfl
      apply (le_div_iff₀ (by positivity : (0:ℝ)<q)).mpr
      exact_mod_cast (Nat.div_mul_le_self (X-1) q).trans (Nat.sub_le _ _)
    exact (logBound P (fun p hpp => (hp p hpp).1) X N q n hX hx hq hn hxq
      ((Nat.le_of_dvd hw hdiv).trans hu) hv).trans (mul_le_mul_of_nonneg_right hh hcap)
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
  exact mul_nonneg (by positivity) hcap

private theorem mass (P : Finset ℕ) (X : ℕ) (hp : InBand P X) :
    (∑ p ∈ P, Real.log p) ≤ Real.log 4 * (2*(X:ℝ)) := by
  have h := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((2*X:ℕ):ℝ) by positivity)
  rw [Chebyshev.theta_eq_sum_primesLE_log,Nat.cast_mul,Nat.cast_ofNat] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) h
  · exact fun p hpp => Nat.mem_primesLE.mpr ⟨(hp p hpp).2.2,(hp p hpp).1⟩
  intro p hpp _
  exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hpp).2.one_le)

private def e (t : ℝ) : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))

private theorem normE (x : ℝ) : ‖e x‖ = 1 := by simp [e,Complex.norm_exp]

private theorem gapE (x y : ℝ) : ‖e x-e y‖ ≤ 2*Real.pi*|y-x| := by
  have h : e x-e y = (Complex.exp (Complex.I*((2*Real.pi*(x-y):ℝ):ℂ))-1)*e y := by
    rw [sub_mul,one_mul]
    unfold e
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h,norm_mul,normE,mul_one,abs_sub_comm y x]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    (by rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)])

private def phase (q a p : ℕ) := e ((a:ℝ) / q * p)

private theorem phaseZ (q a p : ℕ) [NeZero q] :
    phase q a p = ZMod.stdAddChar ((↑(a*p:ℕ)) : ZMod q) := by
  have hh := ZMod.stdAddChar_coe (N:=q) ((a*p:ℕ):ℤ)
  push_cast at hh
  rw [Nat.cast_mul,hh]
  unfold phase e
  push_cast
  congr 1
  ring

private theorem phasePow (q a p : ℕ) [NeZero q] : phase q a p ^ q = 1 := by
  rw [phaseZ,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,
    AddChar.map_zero_eq_one]

private theorem phaseNat (q a p m : ℕ) :
    phase q a p ^ m = e ((a:ℝ) / q * p * m) := by
  unfold phase e
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem sqEq (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

private theorem offDiag (q a p r B : ℕ) [NeZero q] (ha : a.Coprime q)
    (hpr : ¬ p ≡ r [MOD q]) :
    ∑ m ∈ range (q*B), (phase q a p * star (phase q a r))^m = 0 := by
  have hu : phase q a p * star (phase q a r) ≠ 1 := by
    intro h
    have hx : phase q a r * star (phase q a r) = 1 := by
      rw [← sqEq,phase,normE,one_pow,Complex.ofReal_one]
    have hz := right_ne_zero_of_mul_eq_one hx
    have he := mul_right_cancel₀ hz (h.trans hx.symm)
    rw [phaseZ,phaseZ] at he
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp (ZMod.injective_stdAddChar he)
    exact hpr (Nat.ModEq.cancel_left_of_coprime ha.symm hm)
  rw [geom_sum_eq hu,pow_mul,mul_pow,← star_pow,phasePow,phasePow,
    star_one,one_mul,one_pow,sub_self,zero_div]

private def poly (P : Finset ℕ) (b : ℕ → ℂ) (q a m : ℕ) :=
  ∑ p ∈ P, b p * phase q a p ^ m

private theorem squareMass (P : Finset ℕ) (b : ℕ → ℂ) (q a B : ℕ) :
    ((∑ m ∈ range (q*B), ‖poly P b q a m‖^2:ℝ):ℂ) =
      ∑ p ∈ P, ∑ r ∈ P, b p * star (b r) *
        ∑ m ∈ range (q*B), (phase q a p * star (phase q a r))^m := by
  rw [Complex.ofReal_sum]
  simp_rw [sqEq,poly,star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro m _
  rw [star_mul,star_pow,mul_pow]
  ring

private theorem orthMass (b : ℕ → ℂ) (q a B : ℕ) [NeZero q]
    (ha : a.Coprime q) (p r : ℕ) :
    ‖b p * star (b r) * ∑ m ∈ range (q*B), (phase q a p * star (phase q a r))^m‖ ≤
      ‖b p‖ * (↑(q*B:ℕ):ℝ) * (if p ≡ r [MOD q] then ‖b r‖ else 0) := by
  by_cases hn : p ≡ r [MOD q]
  · rw [ite_eq_left hn,norm_mul,norm_mul,norm_star]
    have h : ‖∑ m ∈ range (q*B), (phase q a p * star (phase q a r))^m‖ ≤ (↑(q*B:ℕ):ℝ) := by
      refine (norm_sum_le _ _).trans_eq ?_
      simp [norm_pow,phase,normE]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
  rw [offDiag q a p r B ha hn,ite_eq_right hn,mul_zero,norm_zero,mul_zero]

private theorem massBound (P : Finset ℕ) (b : ℕ → ℂ) (q a X Y N : ℕ)
    (hp : InBand P X) (hx : 0<X) (hn : X≤N) (hq : 0<q) (ha : a.Coprime q)
    (hb : ∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) :
    (∑ m ∈ range (q*(Y/q+1)), ‖poly P b q a m‖^2) ≤
      6*(X:ℝ) * ((Y:ℝ)+q) * (((X:ℝ)/q+1)*cap q N) := by
  have hnz : NeZero q := ⟨hq.ne'⟩
  let B := Y/q+1
  let U := ((X:ℝ)/q+1)*cap q N
  have hu : 0 ≤ U := mul_nonneg (by positivity) (capPos hq (hx.trans_le hn))
  have hc : (↑(q*B:ℕ):ℝ) ≤ (Y:ℝ)+q := by
    have hq' : q*B ≤ Y+q := by
      unfold B
      rw [mul_add,mul_one,mul_comm q (Y/q)]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact_mod_cast hq'
  have hband : (∑ p ∈ P, ‖b p‖) ≤ 6*(X:ℝ) := by
    refine (sum_le_sum (fun p h => hb p (hp p h).1)).trans ((mass P X hp).trans ?_)
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    nlinarith [mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have hsum (p : ℕ) : (∑ r ∈ P, if p ≡ r [MOD q] then ‖b r‖ else 0) ≤ U := by
    rw [← sum_filter]
    let S := P.filter (fun r => p ≡ r [MOD q])
    have hs : InBand S X := fun r hr => hp r (mem_filter.mp hr).1
    refine (sum_le_sum (fun r hr => hb r (hs r hr).1)).trans (apMass S X N q hs hx hn hq ?_)
    intro u h v h'
    exact (mem_filter.mp h).2.symm.trans (mem_filter.mp h').2
  have he : (∑ m ∈ range (q*B), ‖poly P b q a m‖^2) =
      ‖((∑ m ∈ range (q*B), ‖poly P b q a m‖^2:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [he,squareMass]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hband (by positivity : (0:ℝ) ≤ Y+q)) hu))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro p _
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun r _ => orthMass b q a B ha p r)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc (norm_nonneg _)) (hsum p)
    (sum_nonneg (fun _ _ => by split <;> positivity)) (by positivity)

private def D (N Z q : ℕ) : ℝ :=
  let L := Real.log (2*(N:ℝ))
  2*L/Z + 4*(1+Real.log q)/q + 4/(Z:ℝ) + 2*q*(1+L)/N

private theorem logPos {N : ℕ} (hN : 0 < N) : 0 ≤ Real.log (2*(N:ℝ)) := by
  apply Real.log_nonneg
  exact_mod_cast show 1 ≤ 2*N by omega

private theorem Dpos {N Z q : ℕ} (hN : 0<N) (hq : 0<q) : 0 ≤ D N Z q := by
  have h := logPos hN
  have h' : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast show 1 ≤ q from hq)
  unfold D
  dsimp
  positivity

private theorem numeric (X Y N Z q L U M : ℝ)
    (hx : 0≤X) (hy : 0≤Y) (hn : 0<N) (hz : 0<Z) (hq : 0<q) (hl : 0≤L)
    (hm : 0≤M) (hu : M≤U) (hv : M≤2+L)
    (hxy : X*Y ≤ N) (hxz : X≤N/Z) (hyz : Y≤N/Z) :
    Y * (6*X*(Y+q)*((X/q+1)*M)) ≤
      N^2*(6*(2*L/Z+U/q+4/Z+2*q*(1+L)/N)) := by
  have ha : (X*Y)^2 * (M/q) ≤ N^2 * (U/q) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hxy 2) (div_le_div_of_nonneg_right hu hq.le)
      (by positivity) (sq_nonneg _)
  have hb : X*Y*((X+Y)*M) ≤ N*((2*N/Z)*(2+L)) := by
    have hi : X+Y ≤ 2*N/Z := by rw [mul_div_assoc,two_mul]; exact add_le_add hxz hyz
    exact mul_le_mul hxy (mul_le_mul hi hv hm (by positivity)) (by positivity) hn.le
  have hc : X*Y*q*M ≤ N*q*(2*(1+L)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hxy hq.le) (by linarith) hm (by positivity)
  calc
    _ = 6*((X*Y)^2*(M/q) + X*Y*((X+Y)*M) + X*Y*q*M) := by field_simp; ring
    _ ≤ 6*(N^2*(U/q) + N*((2*N/Z)*(2+L)) + N*q*(2*(1+L))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (by norm_num)
    _ = _ := by field_simp; ring

private theorem scaled (X Y N Z q : ℕ) (hn : 0<N) (hz : 0<Z) (hq : 0<q)
    (hxy : X*Y≤N) (hxz : X*Z≤N) (hyz : Y*Z≤N) :
    (Y:ℝ) * (6*X*((Y:ℝ)+q)*(((X:ℝ)/q+1)*cap q N)) ≤
      (N * Real.sqrt (6*D N Z q))^2 := by
  rw [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (Dpos hn hq))]
  exact numeric X Y N Z q (Real.log (2*(N:ℝ))) (4*(1+Real.log q)) (cap q N)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (logPos hn) (capPos hq hn) (min_le_left _ _) (min_le_right _ _)
    (by exact_mod_cast hxy)
    ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hxz))
    ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hyz))

private def kernel (b c : ℕ → ℂ) (u : ℝ) (p m : ℕ) :=
  b p * c m * e (u*p*m)

private theorem rect (P S : Finset ℕ) (b c : ℕ → ℂ) (q a X Y N Z : ℕ)
    (hp : InBand P X) (hs : S ⊆ Ioc 0 Y) (hx : 0<X)
    (hn : 0<N) (hz : 0<Z) (hq : 0<q) (ha : a.Coprime q)
    (hxy : X*Y≤N) (hxz : X*Z≤N) (hyz : Y*Z≤N)
    (hb : ∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖∑ p ∈ P, ∑ m ∈ S, kernel b c ((a:ℝ)/q) p m‖ ≤ N * Real.sqrt (6*D N Z q) := by
  have hu : S ⊆ range (q*(Y/q+1)) := by
    intro m hm
    apply mem_range.mpr
    rw [mul_comm]
    exact lt_of_le_of_lt (mem_Ioc.mp (hs hm)).2 ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _))
  have ht : (S.card : ℝ) ≤ Y := by
    have ht := card_le_card hs
    simpa only [Nat.card_Ioc,Nat.sub_zero] using (Nat.cast_le (α:=ℝ)).mpr ht
  have h1 (m : ℕ) :
      ‖∑ p ∈ P, kernel b c ((a:ℝ)/q) p m‖ ≤ ‖poly P b q a m‖ := by
    have hd : (∑ p ∈ P, kernel b c ((a:ℝ)/q) p m) = c m * poly P b q a m := by
      rw [poly,mul_sum]
      apply sum_congr rfl
      intro p _
      rw [phaseNat,kernel]
      ring
    rw [hd,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc m)
  rw [sum_comm]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun m _ => h1 m)).trans ?_)
  apply le_of_sq_le_sq _ (by positivity)
  have hw := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun m => ‖poly P b q a m‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hw
  have hM := massBound P b q a X Y N hp hx ((Nat.le_mul_of_pos_right X hz).trans hxz) hq ha hb
  exact hw.trans ((mul_le_mul ht
    ((sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans hM)
    (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)).trans (scaled X Y N Z q hn hz hq hxy hxz hyz))

private def idx (W m : ℕ) := (m-1)/W
private def edge (W m : ℕ) := (idx W m + 1)*W

private theorem edge_range {W m : ℕ} (hw : 0<W) (hm : 0 < m) :
    m ≤ edge W m ∧ edge W m < m+W := by
  have h : m-1 < ((m-1)/W + 1)*W := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have ht := Nat.div_mul_le_self (m-1) W
  unfold edge idx
  rw [add_mul,one_mul] at h ⊢
  omega

private theorem inside (P : Finset ℕ) (b c : ℕ → ℂ) (q a X Y N Z W H : ℕ)
    (hp : InBand P X) (hx : 0<X) (hw : 0<W) (hwH : Y < H*W)
    (hn : 0<N) (hz : 0<Z) (hq : 0<q) (ha : a.Coprime q)
    (hxy : X*Y≤N) (hxz : X*Z≤N) (hyz : Y*Z≤N)
    (hb : ∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖∑ p ∈ P, ∑ m ∈ Ioc Z Y, if edge W m ≤ N/p then kernel b c ((a:ℝ)/q) p m else 0‖ ≤
      H * (N * Real.sqrt (6*D N Z q)) := by
  have ht : ∀ m ∈ Ioc Z Y, idx W m ∈ range H := by
    intro m hm
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr
      (lt_of_le_of_lt ((Nat.sub_le m 1).trans (mem_Ioc.mp hm).2) hwH))
  rw [sum_comm,← sum_fiberwise_of_maps_to ht]
  have he : (H:ℝ)*(N*Real.sqrt (6*D N Z q)) =
      ∑ _j ∈ range H, (N*Real.sqrt (6*D N Z q)) := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [he]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j _
  let S := (Ioc Z Y).filter (fun m => idx W m = j)
  let T := P.filter (fun p => (j+1)*W ≤ N/p)
  have hs : S ⊆ Ioc 0 Y := by
    intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Ioc.mpr ⟨hz.trans h1,h2⟩
  have hT : InBand T X := fun p h => hp p (mem_filter.mp h).1
  refine le_trans (le_of_eq (congrArg norm ?_)) (rect T S b c q a X Y N Z hT hs hx hn hz hq ha hxy hxz hyz hb hc)
  rw [sum_comm (s:=T)]
  apply sum_congr rfl
  intro m hm
  unfold T
  rw [sum_filter,edge]
  have hmi := (mem_filter.mp hm).2
  rw [hmi]

private theorem outside (p N Y Z W : ℕ) (b c : ℕ → ℂ) (u : ℝ)
    (hp : p.Prime) (hy : N/p ≤ Y) (hw : 0<W)
    (hb : ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖(∑ m ∈ Ioc Z (N/p), kernel b c u p m) -
      ∑ m ∈ Ioc Z Y, if edge W m ≤ N/p then kernel b c u p m else 0‖ ≤ W * Real.log p := by
  let S := Ioc Z (N/p)
  let U := S.filter (fun m => ¬edge W m ≤ N/p)
  have he : (Ioc Z Y).filter (fun m => edge W m ≤ N/p) =
      S.filter (fun m => edge W m ≤ N/p) := by
    ext m
    simp only [mem_filter,mem_Ioc,S]
    constructor
    · rintro ⟨⟨ha,_⟩,hh⟩
      exact ⟨⟨ha,(edge_range hw (by omega : 0 < m)).1.trans hh⟩,hh⟩
    exact fun h => ⟨⟨h.1.1,h.1.2.trans hy⟩,h.2⟩
  have hs : U ⊆ Ioc (N/p-W) (N/p) := by
    intro m hm
    obtain ⟨hm',hh⟩ := mem_filter.mp hm
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hm'
    have := (edge_range hw (by omega : 0 < m)).2
    exact mem_Ioc.mpr ⟨by omega,hr⟩
  have hu : (U.card : ℝ) ≤ W := by
    have h := card_le_card hs
    rw [Nat.card_Ioc] at h
    exact_mod_cast show U.card ≤ W by omega
  have hl := Real.log_nonneg (by exact_mod_cast hp.one_le : (1:ℝ) ≤ p)
  have hv : (∑ m ∈ S, kernel b c u p m) -
      (∑ m ∈ S with edge W m ≤ N/p, kernel b c u p m) =
      ∑ m ∈ U, kernel b c u p m := sub_eq_iff_eq_add'.mpr
        (sum_filter_add_sum_filter_not S (fun m => edge W m ≤ N/p) (kernel b c u p)).symm
  rw [← sum_filter,he,hv]
  have he' (m : ℕ) : ‖kernel b c u p m‖ ≤ Real.log p := by
    rw [kernel,norm_mul,normE,mul_one,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc m)).trans hb
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun m _ => he' m)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hu hl

private def cost (N Z H q : ℕ) : ℝ :=
  Real.log 4*(2/(H:ℝ)+2/(Z:ℝ)) + H*Real.sqrt (6*D N Z q)

private theorem band (P : Finset ℕ) (b c : ℕ → ℂ) (q a X N Z H : ℕ)
    (hp : InBand P X) (hx : Z ≤ X)
    (hn : 0<N) (hz : 0<Z) (hh : 0<H) (hq : 0<q) (ha : a.Coprime q)
    (hb : ∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖∑ p ∈ P, ∑ m ∈ Ioc Z (N/p), kernel b c ((a:ℝ)/q) p m‖ ≤ N * cost N Z H q := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hxz : X*Z≤N
  · let Y := N/X
    let W := Y/H+1
    have hw : 0<W := Nat.succ_pos _
    have hxy : X*Y≤N := Nat.mul_div_le N X
    have hyz : Y*Z≤N := (Nat.mul_le_mul_left Y hx).trans ((Nat.mul_comm _ _).le.trans hxy)
    have hwi : Y < H*W := by
      rw [Nat.mul_comm H]
      exact (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
    let f := fun p => ∑ m ∈ Ioc Z Y, if edge W m ≤ N/p then kernel b c ((a:ℝ)/q) p m else 0
    have hI : ‖∑ p ∈ P, f p‖ ≤ H * (N * Real.sqrt (6*D N Z q)) :=
      inside P b c q a X Y N Z W H hp (hz.trans_le hx) hw hwi hn hz hq ha hxy hxz hyz hb hc
    have ho (p : ℕ) (h : p ∈ P) :
        ‖(∑ m ∈ Ioc Z (N/p), kernel b c ((a:ℝ)/q) p m) - f p‖ ≤ W * Real.log p :=
      outside p N Y Z W b c _ (hp p h).1 (Nat.div_le_div_left (hp p h).2.1.le (hz.trans_le hx)) hw
        (hb p (hp p h).1) hc
    have hg : (W:ℝ) * X ≤ (N:ℝ)/H + (N:ℝ)/Z := by
      have h1 : (W:ℝ) ≤ (Y:ℝ)/H + 1 := by
        unfold W
        rw [Nat.cast_add,Nat.cast_one]
        refine add_le_add ?_ le_rfl
        exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self Y H)
      calc
        _ ≤ ((Y:ℝ)/H + 1)*X := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = ((X:ℝ)*Y)/H + X := by ring
        _ ≤ _ := add_le_add
          (div_le_div_of_nonneg_right (by exact_mod_cast hxy) (Nat.cast_nonneg _))
          ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hxz))
    have hO : ‖(∑ p ∈ P, ∑ m ∈ Ioc Z (N/p), kernel b c ((a:ℝ)/q) p m) - (∑ p ∈ P, f p)‖ ≤
        N * (Real.log 4*(2/(H:ℝ)+2/(Z:ℝ))) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_sum ho).trans ?_)
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (mass P X hp) (Nat.cast_nonneg W : (0:ℝ) ≤ W)).trans ?_
      calc
        _ = (2*Real.log 4)*((W:ℝ)*X) := by ring
        _ ≤ (2*Real.log 4)*((N:ℝ)/H + (N:ℝ)/Z) := mul_le_mul_of_nonneg_left hg (by positivity)
        _ = _ := by ring
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hO hI).trans_eq (by unfold cost; ring))
  have he (p : ℕ) (h : p ∈ P) : N/p ≤ Z := by
    have hh' : N < Z*p :=
      lt_of_lt_of_le (lt_of_not_ge hxz) ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left Z (hp p h).2.1.le))
    exact ((Nat.div_lt_iff_lt_mul (hp p h).1.pos).mpr hh').le
  rw [sum_eq_zero (fun p h => by rw [Ioc_eq_empty_of_le (he p h),sum_empty]),norm_zero]
  unfold cost
  positivity

private def primeSet (N Z : ℕ) := (Ioc Z (N/Z)).filter Nat.Prime

private def bilinear (b c : ℕ → ℂ) (N Z : ℕ) (u : ℝ) :=
  ∑ p ∈ primeSet N Z, ∑ m ∈ Ioc Z (N/p), kernel b c u p m

private def budget (Z H q N : ℕ) : ℝ :=
  (1+Real.log N/Real.log 2)*N*cost N Z H q

private theorem rational (b c : ℕ → ℂ) (N Z H q a : ℕ)
    (hn : 0<N) (hz : 0<Z) (hh : 0<H) (hq : 0<q) (ha : a.Coprime q)
    (hb : ∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1) :
    ‖bilinear b c N Z ((a:ℝ)/q)‖ ≤ budget Z H q N := by
  let g := fun p : ℕ => Nat.log 2 (p-1)
  have hg : ∀ p ∈ primeSet N Z, g p ∈ range (Nat.log 2 N + 1) := by
    intro p hp
    have h := (mem_Ioc.mp (mem_filter.mp hp).1).2
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.log_mono_right
      (((Nat.sub_le p 1).trans h).trans (Nat.div_le_self _ _)))
  have hp (j : ℕ) : InBand ((primeSet N Z).filter (fun p => g p = j)) (max Z (2^j)) := by
    intro p h
    obtain ⟨hp,hg'⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [← hg']
    have h3 := h2.two_le
    have h4 := Nat.pow_log_le_self 2 (show p-1 ≠ 0 by omega)
    have h5 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
    rw [pow_succ] at h5
    exact ⟨h2,max_lt_iff.mpr ⟨(mem_Ioc.mp h1).1,by unfold g; omega⟩,
      (show p ≤ 2*2^(g p) by unfold g; omega).trans (Nat.mul_le_mul_left _ (le_max_right _ _))⟩
  have hl : ((Nat.log 2 N+1:ℕ):ℝ) ≤ 1 + Real.log N/Real.log 2 := by
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    refine add_le_add le_rfl ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr ?_)
    have hx : (2:ℝ)^Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have hv := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hv
    exact hv
  have ht : 0 ≤ cost N Z H q := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    unfold cost
    positivity
  unfold bilinear
  rw [← sum_fiberwise_of_maps_to hg]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ =>
    band _ b c q a _ N Z H (hp j) (le_max_left _ _) hn hz hh hq ha hb hc)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul,budget,mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (by positivity)

private theorem abel (B N : ℕ) (hb : B ≤ N) (f g : ℕ → ℂ) :
    (∑ n ∈ Icc B N, f n*g n) =
      (∑ n ∈ Icc B N, f n) * g N +
        ∑ i ∈ Ico B N, (∑ n ∈ Icc B i, f n) * (g i-g (i+1)) := by
  induction N,hb using Nat.le_induction with
  | base => simp
  | succ N h ih =>
    rw [sum_Icc_succ_top (by omega : B ≤ N+1),sum_Icc_succ_top (by omega : B ≤ N+1),
      sum_Ico_succ_top h,ih]
    ring

private def coeff (N Z : ℕ) (F : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ p ∈ primeSet N Z, ∑ m ∈ Ioc Z N, if p*m=t then F p m else 0

private theorem grouped (N Z y : ℕ) (F : ℕ → ℕ → ℂ) (g : ℕ → ℂ)
    (hz : 0<Z) (hy : y ≤ N) :
    (∑ t ∈ Icc 1 y, coeff N Z F t * g t) =
      ∑ p ∈ primeSet y Z, ∑ m ∈ Ioc Z (y/p), F p m * g (p*m) := by
  have hs : primeSet y Z ⊆ primeSet N Z := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hr.trans (Nat.div_le_div_right hy)⟩,h2⟩
  have he (p : ℕ) (hp : p ∈ primeSet N Z) (h : p ∉ primeSet y Z) :
      (∑ m ∈ Ioc Z (y/p), F p m * g (p*m)) = 0 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have hh : y/Z < p := lt_of_not_ge (fun hi => h (mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1,hi⟩,h2⟩))
    have h' : y < Z*p := (Nat.div_lt_iff_lt_mul hz).mp hh |>.trans_eq (Nat.mul_comm _ _)
    rw [Ioc_eq_empty_of_le ((Nat.div_lt_iff_lt_mul h2.pos).mpr h').le,sum_empty]
  rw [sum_subset hs he]
  simp_rw [coeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have pp := (mem_filter.mp hp).2
  rw [sum_comm]
  have hf : (Ioc Z N).filter (fun m => p*m ∈ Icc 1 y) = Ioc Z (y/p) := by
    ext m
    simp only [mem_filter,mem_Ioc,mem_Icc]
    constructor
    · rintro ⟨⟨h1,_⟩,_,h2⟩
      exact ⟨h1,(Nat.le_div_iff_mul_le pp.pos).mpr ((Nat.mul_comm _ _).le.trans h2)⟩
    rintro ⟨hl,hr⟩
    have h' : p*m ≤ y := (Nat.mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le pp.pos).mp hr)
    exact ⟨⟨hl,hr.trans ((Nat.div_le_self _ _).trans hy)⟩,Nat.mul_pos pp.pos (hz.trans hl),h'⟩
  rw [← hf,sum_filter]
  apply sum_congr rfl
  intro m _
  simp_rw [ite_mul,zero_mul]
  exact sum_ite_eq _ _ (fun t => F p m * g t)

private theorem bridge (b c : ℕ → ℂ) (N Z y : ℕ) (u v : ℝ)
    (hz : 0<Z) (hy : y ≤ N) :
    (∑ t ∈ Icc 1 y, coeff N Z (kernel b c u) t * e (v*t)) = bilinear b c y Z (u+v) := by
  rw [grouped N Z y _ (fun t => e (v*t)) hz hy,bilinear]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro m _
  unfold kernel e
  rw [mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

private theorem total (b c : ℕ → ℂ) (N Z H q a : ℕ)
    (hn : 0<N) (hz : 0<Z) (hh : 0<H) (hq : 0<q) (ha : a.Coprime q)
    (hb : ∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) (hc : ∀ m, ‖c m‖ ≤ 1) (v : ℝ) :
    ‖bilinear b c N Z ((a:ℝ)/q+v)‖ ≤
      budget Z H q N + 2*Real.pi*|v| * ∑ y ∈ Ico 1 N, budget Z H q y := by
  let u := (a:ℝ)/q
  let F := coeff N Z (kernel b c u)
  have hp (y : ℕ) (hy : y ∈ Icc 1 N) : ‖∑ t ∈ Icc 1 y, F t‖ ≤ budget Z H q y := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hy
    have he := bridge b c N Z y u 0 hz hr
    simp only [zero_mul,add_zero,show e 0 = 1 by simp [e],mul_one] at he
    exact (congrArg norm he).le.trans (rational b c y Z H q a hl hz hh hq ha hb hc)
  rw [← bridge b c N Z N u v hz le_rfl,abel 1 N hn F (fun t => e (v*t))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,normE,mul_one]
    exact hp N (mem_Icc.mpr ⟨hn,le_rfl⟩)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro y hy
  obtain ⟨hl,hr⟩ := mem_Ico.mp hy
  rw [norm_mul,mul_comm (2*Real.pi*|v|)]
  have hv : ‖e (v*y) - e (v*((y+1:ℕ):ℝ))‖ ≤ 2*Real.pi*|v| := by
    convert gapE (v*y) (v*((y+1:ℕ):ℝ)) using 2
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_sub_cancel_left]
  exact mul_le_mul (hp y (mem_Icc.mpr ⟨hl,hr.le⟩)) hv (norm_nonneg _)
    ((norm_nonneg _).trans (hp y (mem_Icc.mpr ⟨hl,hr.le⟩)))

end
end RationalBilinear

open RationalBilinear

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.HyperbolaRationalArcProductPrefix : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t:ℝ):ℂ)*Complex.I)

    ∃ C : ℝ, 0 < C ∧ ∀ b c : ℕ → ℂ, ∀ N Z H q a : ℕ,
    0 < N → 0 < Z → 0 < H → 0 < q → Nat.Coprime a q →
    (∀ p, Nat.Prime p → ‖b p‖ ≤ Real.log p) → (∀ m, ‖c m‖ ≤ 1) →
    let B := fun y : ℕ =>
      let L := Real.log (2*(y:ℝ))
      let D := 2*L/Z + 4*(1+Real.log q)/q + 4/(Z:ℝ) + 2*q*(1+L)/y
      (1+Real.log y/Real.log 2)*y*
        (Real.log 4*(2/(H:ℝ)+2/(Z:ℝ)) + H*Real.sqrt (C*D))
    ∀ β : ℝ,
      ‖∑ p ∈ (Finset.Ioc Z (N/Z)).filter Nat.Prime, ∑ m ∈ Finset.Ioc Z (N/p),
         b p * c m * e (((a:ℝ)/q+β)*p*m)‖ ≤
        B N + 2*Real.pi*|β| * ∑ y ∈ Finset.Ico 1 N, B y) := by
  classical
  intro e
  refine ⟨6,by norm_num,?_⟩
  intro b c N Z H q a hn hz hh hq ha hb hc B v
  have he : e = RationalBilinear.e := by
    funext t
    unfold e RationalBilinear.e
    push_cast
    congr 1
    ring
  rw [he]
  exact total b c N Z H q a hn hz hh hq ha hb hc v
