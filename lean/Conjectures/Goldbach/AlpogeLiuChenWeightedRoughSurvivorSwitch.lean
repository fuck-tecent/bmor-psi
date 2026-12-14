import Conjectures.Goldbach.AlpogeLiuChenPositiveSwitching

/- The pointwise switching argument is adapted from the positive-switching proof
of stardustlc666, released under Apache 2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/25bf975682d6fb964546be7cc2dda6c4f15c3f89
The sifted prime and semiprime cases keep their individual weights. -/

open LiuChen Finset

namespace WeightedRoughSurvivors

private noncomputable def survivors (N : ℕ) (z y Y : ℝ) : Finset ℕ :=
  (LiuChen.primes N).filter fun b =>
    Y < (b : ℝ) ∧ ¬b ∣ N ∧ 2 ≤ N-b ∧ (N-b).primeFactorsList.length ≤ 2 ∧
      (∀ q ∈ (N-b).primeFactors, z ≤ (q : ℝ)) ∧
      ((N-b).Prime ∨ ∃ q ∈ (N-b).primeFactors, y ≤ (q : ℝ))

private noncomputable def goodMass (N : ℕ) (z y Y : ℝ) (b : ℕ) : ℝ :=
  if b ∈ survivors N z y Y then prob ((b : ℝ) / N) else 0

private theorem goodMass_nonneg (N : ℕ) (z y Y : ℝ) (b : ℕ) :
    0 ≤ goodMass N z y Y b := by
  unfold goodMass
  split
  · exact (probBd _).1
  · exact le_rfl

private theorem survivors_subset (N : ℕ) (z y Y : ℝ) :
    survivors N z y Y ⊆ I N := by
  intro b hb
  obtain ⟨hbpr, _, _, hm, _⟩ := mem_filter.mp hb
  have h := mem_Icc.mp (mem_filter.mp hbpr).1
  exact mem_Ico.mpr ⟨by omega, by omega⟩

private theorem goodMass_sum (N : ℕ) (z y Y : ℝ) :
    ∑ b ∈ I N, goodMass N z y Y b =
    ∑ b ∈ survivors N z y Y, prob ((b : ℝ)/N) := by
  classical
  simp only [goodMass, ← Finset.sum_filter]
  have h : (I N).filter (fun b => b ∈ survivors N z y Y) = survivors N z y Y := by
    ext b
    exact ⟨fun hb => (mem_filter.mp hb).2,
      fun hb => mem_filter.mpr ⟨survivors_subset N z y Y hb, hb⟩⟩
  rw [h]

private theorem two_factors {m : ℕ} (hm : 2 ≤ m)
    (hlen : m.primeFactorsList.length ≤ 2) (hnp : ¬ m.Prime) :
    ∃ q r, m.primeFactorsList = [q,r] := by
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  generalize hl : m.primeFactorsList = l at hlen hprod ⊢
  cases l with
  | nil =>
    simp at hprod
    omega
  | cons q tail =>
    cases tail with
    | nil =>
      simp at hprod
      exact (hnp (hprod ▸ Nat.prime_of_mem_primeFactorsList
        (show q ∈ m.primeFactorsList by simp [hl]))).elim
    | cons r tail =>
      cases tail with
      | nil => exact ⟨q,r,rfl⟩
      | cons s tail => simp at hlen

private theorem short_mark {z y : ℝ} {v : ℕ → ℝ} {m : ℕ} (hm : 2 ≤ m)
    (hv : ∀ p, 0 ≤ v p ∧ v p ≤ 1) (hv0 : ∀ p : ℕ, (p : ℝ) < y → v p = 0)
    (sift : ∀ p ∈ m.primeFactorsList, z ≤ (p : ℝ)) (hlen : m.primeFactorsList.length ≤ 2)
    (hbad : ¬ (m.Prime ∨ ∃ p ∈ m.primeFactors, y ≤ (p : ℝ))) :
    2 ≤ marked z v m := by
  classical
  obtain ⟨q,r,hlist⟩ := two_factors hm hlen (fun h => hbad (Or.inl h))
  have hq : q ∈ m.primeFactorsList := by simp [hlist]
  have hr : r ∈ m.primeFactorsList := by simp [hlist]
  let J := m.primeFactors.filter (fun p : ℕ => z ≤ (p : ℝ))
  let w : ℕ → ℝ := fun p => (1-v p)*(1+(if p^2 ∣ m then 1 else 0))
  have hj {p : ℕ} (hp : p ∈ m.primeFactorsList) : p ∈ J :=
    mem_filter.mpr ⟨Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp, sift p hp⟩
  have hvzero {p : ℕ} (hp : p ∈ m.primeFactorsList) : v p = 0 :=
    hv0 p (lt_of_not_ge (fun h => hbad (Or.inr
      ⟨p, Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp, h⟩)))
  have hw (p : ℕ) : 1 - v p ≤ w p := by
    dsimp only [w]
    split_ifs <;> nlinarith [(hv p).2]
  have hw0 (p : ℕ) : 0 ≤ w p := (sub_nonneg.mpr (hv p).2).trans (hw p)
  by_cases hqr : q = r
  · subst r
    have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
    rw [hlist] at hprod
    have hdiv : q^2 ∣ m := by
      rw [← hprod]
      simp [pow_two]
    have hsum := single_le_sum (s := J) (f := w) (fun p _ => hw0 p) (hj hq)
    change (2 : ℝ) ≤ ∑ p ∈ J, w p
    norm_num [w, hvzero hq, hdiv] at hsum ⊢
    exact hsum
  · have hsub : ({q,r} : Finset ℕ) ⊆ J := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hj hq
      · exact hj hr
    have hsum := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw0 p)
    simp only [sum_insert (show q ∉ ({r} : Finset ℕ) by simpa using hqr), sum_singleton] at hsum
    change (2 : ℝ) ≤ ∑ p ∈ J, w p
    linarith only [hsum, hw q, hw r, hvzero hq, hvzero hr]

private noncomputable def weightedCost (N b : ℕ) (z y Y : ℝ) (v U : ℕ → ℝ) : ℝ :=
  let L := Real.log N
  L*goodMass N z y Y b + peak*L*unitErr N b + peak*L*repeatErr N y b +
    peak*squareErr N b + L/4*row N b z y v U

private theorem weightedDirectBound {N b : ℕ} {z y Y : ℝ} {v U : ℕ→ℝ}
    (hN:4 ≤ N) (even:Even N) (hz:2 < z) (hzy:z < y) (hyY:y < Y) (cube:(N:ℝ) < y^3)
    (hv:∀ p,0 ≤ v p ∧ v p ≤ 1) (hv0:∀ p:ℕ,(p:ℝ) < y → v p=0) (hU:∀ n,0 ≤ U n)
    (hU1:∀ p:ℕ,p.Prime → Y < (p:ℝ) → 1 ≤ U p) (hb:b∈I N) :
    direct N b z Y v ≤ weightedCost N b z y Y v U := by
  classical
  let L := Real.log (N:ℝ)
  let W := prob ((b:ℝ)/N)
  have Wbd := probBd ((b:ℝ)/N)
  change 0 ≤ W ∧ W ≤ peak at Wbd
  have L0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have P0 : 0 ≤ peak := by norm_num [peak]
  have PL := mul_nonneg P0 L0
  have g0 := mul_nonneg L0 (goodMass_nonneg N z y Y b)
  have u0 := mul_nonneg PL (unit0 N b)
  have r0 := mul_nonneg PL (repeat0 N y b)
  have s0 := mul_nonneg P0 (square0 N b)
  have t0 := mul_nonneg (div_nonneg L0 (by norm_num : (0:ℝ) ≤ 4)) (row0 (N:=N) (b:=b) (z:=z) (y:=y) (fun p => (hv p).1) hU)
  have nonneg : 0 ≤ weightedCost N b z y Y v U := by unfold weightedCost; change 0 ≤ L*_+peak*L*_+peak*L*_+peak*_+L/4*_; linarith only [g0,u0,r0,s0,t0]
  by_cases ns : ¬Sift N b z
  · simpa only [direct,if_neg ns,mul_zero] using nonneg
  have sieve := not_not.mp ns
  rw [direct,if_pos sieve]
  let p := b.minFac
  by_cases no : ¬(p.Prime ∧ Y < (p:ℝ) ∧ ¬p∣N ∧ b=p^(b.factorization p))
  · simpa only [show source N Y b=0 from if_neg no,zero_mul] using nonneg
  have hs := not_not.mp no
  rw [show source N Y b=Real.log (p:ℝ) from if_pos hs]
  have ⟨hp,py,pN,power⟩ := hs
  have ⟨bpos,bN⟩ := mem_Ico.mp hb
  have mp : 0 < N-b := by omega
  have log0 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp.one_lt.le)
  have logL : Real.log p ≤ L := Real.log_le_log (by exact_mod_cast hp.pos)
    (by exact_mod_cast (Nat.minFac_le bpos).trans bN.le)
  have coeff : 1-marked z v (N-b)/2 ≤ 1 := by linarith [mark0 hv (N-b) (z:=z)]
  have simple : Real.log p*W*(1-marked z v (N-b)/2) ≤ peak*L := by
    apply (mul_le_of_le_one_right (mul_nonneg log0 Wbd.1) coeff).trans
    exact (mul_le_mul logL Wbd.2 Wbd.1 L0).trans_eq (mul_comm _ _)
  change Real.log p*W*(1-marked z v (N-b)/2) ≤ L*goodMass N z y Y b +peak*L*unitErr N b+
    peak*L*repeatErr N y b+peak*squareErr N b+L/4*row N b z y v U
  have e2 : b.factorization p ≤ 2 := by
    by_contra! e3
    have hn := calc
      p^3 ≤ p^(b.factorization p) := Nat.pow_le_pow_right hp.pos e3
      _ = b := power.symm
    have hl : y^3 ≤ (p:ℝ)^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
    have hu : (p:ℝ)^3 ≤ N := by exact_mod_cast hn.trans bN.le
    linarith
  rcases (show b.factorization p=0 ∨ b.factorization p=1 ∨ b.factorization p=2 by omega) with e|e|e
  · rw [e,pow_zero] at power
    have bad : p=1 := by change b.minFac=1; simp [power]
    exact False.elim (hp.ne_one bad)
  · rw [e,pow_one] at power
    have bp : b.Prime := power ▸ hp
    have nbd : ¬b∣N := power ▸ pN
    have Ub := hU1 b bp (power ▸ py)
    by_cases unit : N-b=1
    · have eu : unitErr N b=1 := if_pos (by omega)
      rw [eu,mul_one]; linarith only [simple,g0,r0,s0,t0]
    have m2 : 2 ≤ N-b := by omega
    have sift : ∀ q∈(N-b).primeFactorsList,z ≤ (q:ℝ) := by
      intro q hq
      have qp := Nat.prime_of_mem_primeFactorsList hq
      have qd := Nat.dvd_of_mem_primeFactorsList hq
      have qN : ¬q∣N := by
        intro qN
        have dd := Nat.dvd_sub qN qd
        rw [show N-(N-b)=b by omega] at dd
        have eq : q=b := (Nat.dvd_prime bp).mp dd |>.resolve_left qp.ne_one
        exact nbd (eq ▸ qN)
      have q2 : q≠2 := by rintro rfl; exact qN (even_iff_two_dvd.mp even)
      have qlt : 2 < q := lt_of_le_of_ne qp.two_le (Ne.symm q2)
      have qmem : q∈primes N := mem_filter.mpr ⟨mem_Icc.mpr ⟨qp.two_le,(Nat.le_of_mem_primeFactorsList hq).trans (Nat.sub_le ..)⟩,qp⟩
      exact le_of_not_gt (fun h => sieve q qmem qlt h qN qd)
    by_cases len : (N-b).primeFactorsList.length ≤ 2
    · by_cases hgood : (N-b).Prime ∨ ∃ q ∈ (N-b).primeFactors, y ≤ (q : ℝ)
      · have weight : goodMass N z y Y b = W := by
          apply if_pos
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨bp.two_le,bN.le⟩,bp⟩,
            power ▸ py, nbd, m2, len,
            fun q hq => sift q (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hq), hgood⟩
        have hlog : Real.log p * W ≤ L * W := mul_le_mul_of_nonneg_right logL Wbd.1
        have hterm := mul_le_of_le_one_right (mul_nonneg log0 Wbd.1) coeff
        rw [weight]
        linarith only [hlog,hterm,u0,r0,s0,t0]
      · have marks := short_mark m2 hv hv0 sift len hgood
        have negative := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg log0 Wbd.1)
          (show 1-marked z v (N-b)/2 ≤ 0 by linarith)
        linarith only [negative,g0,u0,r0,s0,t0]
    have th := factorsCase mp (show 0 < y by linarith) (lt_of_le_of_lt (by exact_mod_cast Nat.sub_le N b) cube) hv hv0 sift (lt_of_not_ge len)
    rcases th with hm|⟨r,rp,ry,rd⟩|⟨q,r,s,qp,rp,sp,qz,ry,sy,rne,prod,vc⟩
    · have negative := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg log0 Wbd.1) (show 1-marked z v (N-b)/2 ≤ 0 by linarith)
      linarith only [negative,g0,u0,r0,s0,t0]
    · have divr : r∣N-b := (dvd_pow_self r (by decide : 2≠0)).trans rd
      have charge := repeatPay ry ((Nat.le_of_dvd mp divr).trans (Nat.sub_le ..)) rd
      have extra := le_mul_of_one_le_right PL charge
      linarith only [simple,extra,g0,u0,s0,t0]
    · have bucketMem {p:ℕ} {a:ℝ} (hp:p.Prime) (h:a ≤ (p:ℝ)) (d:p∣N-b) : p∈bucket N a :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,(Nat.le_of_dvd mp d).trans (Nat.sub_le ..)⟩,hp⟩,h⟩
      have qd : q∣N-b := prod ▸ (dvd_mul_right q r).trans (dvd_mul_right (q*r) s)
      have rd : r∣N-b := prod ▸ (dvd_mul_left r q).trans (dvd_mul_right (q*r) s)
      have sd : s∣N-b := prod ▸ dvd_mul_left s (q*r)
      have charge := rowPay hb (bucketMem qp qz qd) (bucketMem rp ry rd) (bucketMem sp sy sd)
        rne prod (fun n => (hv n).1) hU Ub
      change 2*(W*v r*v s) ≤ row N b z y v U at charge
      have term := mul_le_mul_of_nonneg_left vc (mul_nonneg log0 Wbd.1)
      have cap := mul_le_mul_of_nonneg_right logL (mul_nonneg (mul_nonneg Wbd.1 (hv r).1) (hv s).1)
      have budget := mul_le_mul_of_nonneg_left charge L0
      nlinarith only [term,cap,budget,g0,u0,r0,s0]
  · rw [e] at power
    have pay := mul_le_mul_of_nonneg_left (squarePay hp power.symm bN.le) P0
    have bound := (mul_le_of_le_one_right (mul_nonneg log0 Wbd.1) coeff).trans
      (mul_le_mul_of_nonneg_left Wbd.2 log0)
    linarith only [pay,bound,g0,u0,r0,t0]



end WeightedRoughSurvivors

open WeightedRoughSurvivors

theorem Conjectures.Goldbach.AlpogeLiuChenWeightedRoughSurvivorSwitch : (by
  classical
  exact
    let WA := fun t : ℝ => if t ∈ Set.Icc (0 : ℝ) 1 then (3/5)*t^2*(1-t) else 0
    let WB := fun t : ℝ => WA (1-t)
    let P : ℝ := 4/45
    let primes := fun N : ℕ => (Finset.Icc 2 N).filter Nat.Prime
    let R := fun (N : ℕ) (z y Y : ℝ) =>
      ∑ p ∈ (primes N).filter (fun (p : ℕ) =>
        Y < (p : ℝ) ∧ ¬p ∣ N ∧ 2 ≤ N-p ∧ (N-p).primeFactorsList.length ≤ 2 ∧
          (∀ q ∈ (N-p).primeFactors, z ≤ (q : ℝ)) ∧
          ((N-p).Prime ∨ ∃ q ∈ (N-p).primeFactors, y ≤ (q : ℝ))),
        WA ((p : ℝ)/(N : ℝ))
    let source := fun (N : ℕ) (Y : ℝ) (b : ℕ) =>
      let p := b.minFac
      if p.Prime ∧ Y < (p : ℝ) ∧ ¬p ∣ N ∧ b = p^(b.factorization p)
      then Real.log (p : ℝ) else 0
    let marks := fun (z : ℝ) (v : ℕ → ℝ) (m : ℕ) =>
      ∑ q ∈ m.primeFactors.filter (fun (q : ℕ) => z ≤ (q : ℝ)),
        (1-v q)*(1+(if q^2 ∣ m then 1 else 0))
    ∀ (N : ℕ) (z y Y : ℝ) (v U : ℕ → ℝ),
      4 ≤ N → Even N → 2 < z → z < y → y < Y → (N : ℝ) < y^3 →
      (∀ p, 0 ≤ v p ∧ v p ≤ 1) →
      (∀ p : ℕ, (p : ℝ) < y → v p=0) →
      (∀ n, 0 ≤ U n) →
      (∀ p : ℕ, p.Prime → Y < (p : ℝ) → 1 ≤ U p) →
      let L := Real.log (N : ℝ)
      let A := ∑ b ∈ Finset.Ico 1 N, source N Y b * WA ((b : ℝ)/(N : ℝ)) *
        (if ∀ p ∈ (primes N), (2 : ℕ) < p → (p : ℝ) < z → ¬p ∣ N → ¬p ∣ (N-b)
         then (1-marks z v (N-b)/2) else 0)
      let B := (1/2 : ℝ)* ∑ q ∈ (primes N).filter (fun (p : ℕ) => z ≤ (p : ℝ)),
        ∑ r ∈ (primes N).filter (fun (p : ℕ) => y ≤ (p : ℝ)),
        ∑ s ∈ (primes N).filter (fun (p : ℕ) => y ≤ (p : ℝ)),
          if q*r*s < N then
            WB ((q*r*s : ℕ) / (N : ℝ))*v r*v s*U (N-q*r*s)
          else 0
      A - L*B/2 - P*(L*(N : ℝ)/(y-1)+L+Real.log 4*Real.sqrt (N : ℝ))
        ≤ L*R N z y Y) := by
  classical
  intro WA WB P pr R src marks N z y Y v U hN even hz hzy hyY cube hv hv0 hU hU1 L A B
  have ep : P=peak := rfl
  have eL : L=Real.log N := rfl
  have ea : A=∑ b∈I N,direct N b z Y v := by
    dsimp only [A,direct]
    apply sum_congr rfl; intro b _
    have eqsrc : src N Y b=source N Y b := by dsimp only [src,source]
    have eqW : WA ((b:ℝ)/N)=prob ((b:ℝ)/N) := by dsimp only [WA,prob]
    have eqM : marks z v (N-b)=marked z v (N-b) := by
      apply sum_congr rfl; intro q _
      by_cases h:q^2∣N-b <;> simp [h]
    rw [eqsrc,eqW,eqM]
    apply congrArg (fun x : ℝ => source N Y b * prob ((b:ℝ)/N) * x)
    refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
    apply propext
    simp [Sift,pr,primes]
  have eb : B=(1/2:ℝ)*mass N z y v U := by rw [massNested]; rfl
  have er : R N z y Y = ∑ b ∈ survivors N z y Y, prob ((b : ℝ)/N) := rfl
  rw [ea,eb,er,ep,eL]
  have L0 : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1≤N))
  have P0 : 0≤peak := by norm_num [peak]
  have PL := mul_nonneg P0 L0
  have bd := sum_le_sum (s:=I N) (fun b hb => weightedDirectBound hN even hz hzy hyY cube hv hv0 hU hU1 hb)
  simp only [weightedCost,sum_add_distrib,←mul_sum,goodMass_sum] at bd
  have a2 := mul_le_mul_of_nonneg_left (unitSum N) PL
  have a3 := mul_le_mul_of_nonneg_left (repeatSum N y (by linarith)) PL
  have a4 := mul_le_mul_of_nonneg_left (squareSum N) P0
  have a5 := mul_le_mul_of_nonneg_left (sumRow N z y (fun p => (hv p).1) hU) (div_nonneg L0 (by norm_num : (0:ℝ)≤4))
  have eq : peak*Real.log N*((N:ℝ)/(y-1))=peak*(Real.log N*(N:ℝ)/(y-1)) := by ring
  rw [eq] at a3
  linarith only [bd,a2,a3,a4,a5]
