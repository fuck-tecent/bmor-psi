import Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLattice
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicNoncoprimeSpectrumBudget
open Real Finset
set_option maxRecDepth 5500 in
set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDyadicStretchedSignedBudget : (by
  classical
  exact
    let selector := fun (k : ℕ) (r : ℝ) =>
      Real.sinc (Real.pi*(k : ℝ)*(r-1))^2
    let coprimePart := fun (M n m : ℕ) =>
      ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ∣ n*m), p^(M.factorization p)
    let proj := fun (d s : ℕ) => if d ∣ s then (d.totient : ℝ) else 0
    let signedCoeff := fun (M lo hi n m : ℕ) =>
      if Odd n ∧ Odd m then
        let c := coprimePart M n m
        proj (2^hi*c) (n+m)-proj (2^(lo-1)*c) (n+m)
      else 0
    let Λ := ArithmeticFunction.vonMangoldt
    let weight := fun (N k n m : ℕ) (η : ℝ) =>
      let x := (n : ℝ)/(N : ℝ)
      let y := (m : ℝ)/(N : ℝ)
      let r := x+y
      let anchor := fun t : ℕ => if t = 0 then (0 : ℝ) else 1-(t : ℝ)^(η-5/2)
      Real.sqrt (x*y)*r^64*Real.exp (84*(1-r))*selector k r*
        Λ n*Λ m*anchor n*anchor m
    ∀ (M lo hi : ℕ), Odd M → 1 ≤ lo → lo ≤ hi →
      let N := 2^hi*M
      let k : ℕ := 2^(hi-(lo-1))
      4000000000000000000 ≤ N →
      ∀ η : ℝ, 0 < η → η ≤ 1/16 →
        let mass := fun p : ℕ × ℕ => signedCoeff M lo hi p.1 p.2*weight N k p.1 p.2 η
        Summable mass ∧
        -(1/65536 : ℝ) ≤ (∑' p : ℕ × ℕ, mass p)/((N : ℝ)*(N.totient : ℝ))) := by
  classical
  intro sel cp proj signed vm w M lo hi ho hlo hhi N k hN η _ hη mass
  let d := 2^(lo-1)*M
  have hM : 0<M := by obtain ⟨j,hj⟩:=ho;omega
  have hd : 0<d := by dsimp only [d];positivity
  have hk : 0<k := by dsimp only [k];positivity
  have hNpos : 0<N := by omega
  have heN : N=k*d := by
    dsimp only [N,k,d];rw [←mul_assoc,←pow_add];congr 2;omega
  have hdN : d ∣ N := ⟨k,by rw [heN];ring⟩
  let D := fun p:ℕ×ℕ=>NoncoprimeBudget.defect M lo hi p.1 p.2
  obtain ⟨hD,hdb⟩ := NoncoprimeBudget.total M lo hi hM hhi hN
  change Summable D at hD
  change (∑' p,D p)/((N:ℝ)*N.totient)  ≤  1/65536 at hdb
  have hD0 (p:ℕ×ℕ) : 0 ≤ D p := NoncoprimeBudget.def_pos M lo hi p.1 p.2 (by omega)
  let a := fun n:ℕ=>if n=0 then (0:ℝ) else 1-(n:ℝ)^(η-5/2)
  have ha (n:ℕ) : 0  ≤  a n ∧ a n ≤ 1 := by
    by_cases hn:n=0
    · simp [a,hn]
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have ht := rpow_le_one_of_one_le_of_nonpos hn1 (show η-5/2 ≤ 0 by linarith)
    simp only [a,if_neg hn]; constructor <;> linarith [rpow_nonneg (Nat.cast_nonneg n) (η-5/2)]
  have H := Conjectures.Goldbach.AlpogeRouteRatiosSqrtIntegerStretchedSincLattice k hk
  have hw (n m:ℕ) : 0  ≤  w N k n m η ∧ w N k n m η  ≤  NoncoprimeBudget.weight N n m := by
    let x := (n:ℝ)/N
    let y := (m:ℝ)/N
    let r := x+y
    let base := sqrt (x*y)*r^64*exp (84*(1-r))
    have hbase : 0 ≤ base := by dsimp only [base];positivity
    have hvm (i:ℕ) : 0 ≤ vm i := ArithmeticFunction.vonMangoldt_nonneg
    have hsel : 0  ≤  sel k r := sq_nonneg _
    have hs : sel k r  ≤  sinc (π*(r-1))^2 := by simpa only [sel,Nat.cast_one,mul_one] using H.1 r
    change 0  ≤  base*sel k r*vm n*vm m*a n*a m ∧ base*sel k r*vm n*vm m*a n*a m  ≤  base*sinc (π*(r-1))^2*vm n*vm m
    have hpos := (ha n).1;have hpos' := (ha m).1
    refine ⟨by positivity,?_⟩
    calc
      _  ≤  base*sinc (π*(r-1))^2*vm n*vm m*1*1 := by gcongr <;> first | exact (ha _).2 | assumption
      _ = _ := by ring
  have hproj (u s:ℕ) : 0 ≤ proj u s := by dsimp only [proj];split_ifs <;> positivity
  have hbad (z:ℕ×ℕ) (hc:¬N.Coprime (z.1*z.2)) : |mass z|  ≤  D z := by
    by_cases hz : Odd z.1 ∧ Odd z.2
    · let s := z.1+z.2
      let t := cp M z.1 z.2
      let A := proj (2^hi*t) s
      let B := proj (2^(lo-1)*t) s
      have hA : 0 ≤ A := hproj _ _
      have hB : 0 ≤ B := hproj _ _
      have he : D z = NoncoprimeBudget.weight N z.1 z.2*(A+B) :=
        if_pos (show Odd z.1 ∧ Odd z.2 ∧ ¬N.Coprime (z.1*z.2) from ⟨hz.1,hz.2,hc⟩)
      rw [he]
      have hmass : mass z=(A-B)*w N k z.1 z.2 η := by simp only [mass,signed,if_pos hz];rfl
      rw [hmass,abs_mul,abs_of_nonneg (hw _ _).1,mul_comm (NoncoprimeBudget.weight ..)]
      exact mul_le_mul (abs_le.mpr ⟨by linarith only [hA],by linarith only [hB]⟩) (hw _ _).2 (hw _ _).1 (add_nonneg hA hB)
    · have h0 : mass z=0 := by simp [mass,signed,hz]
      simpa only [h0,abs_zero] using hD0 z
  have hgood (z:ℕ×ℕ) (hc:N.Coprime (z.1*z.2)) :
      0 ≤ mass z ∧ (z.1+z.2 ≠ N → mass z=0) := by
    by_cases hz : Odd z.1 ∧ Odd z.2
    · have ht : cp M z.1 z.2=M := by
        dsimp only [cp]
        rw [filter_true_of_mem,←Nat.prod_primeFactors_pow_factorization hM.ne']
        intro p hp hh
        have hMN : M∣N := dvd_mul_left _ _
        have hg := Nat.dvd_gcd (dvd_trans (Nat.dvd_of_mem_primeFactors hp) hMN) hh
        rw [hc.gcd_eq_one] at hg
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hg
      have he : mass z=(proj N (z.1+z.2)-proj d (z.1+z.2))*w N k z.1 z.2 η := by
        simp only [mass,signed,if_pos hz,ht];rfl
      by_cases hn:z.1+z.2=N
      · rw [he,hn]
        have hh : (d.totient:ℝ)  ≤  N.totient := by
          exact_mod_cast Nat.le_of_dvd (Nat.totient_pos.mpr hNpos) (Nat.totient_dvd_of_dvd hdN)
        simp only [proj,if_pos (dvd_refl N),if_pos hdN,ne_eq,not_true_eq_false,false_implies,true_and,and_true]
        exact mul_nonneg (sub_nonneg.mpr hh) (hw _ _).1
      have hzero : mass z=0 := by
        rw [he]
        by_cases hds:d∣z.1+z.2
        · have hs := H.2 d N (z.1+z.2) hd heN hds
          rw [if_neg hn] at hs
          change sel k (((z.1+z.2:ℕ):ℝ)/N)=0 at hs
          push_cast at hs
          dsimp only [w]
          rw [←add_div,hs]
          ring
        · have hns : ¬N∣z.1+z.2 := fun h=>hds (dvd_trans hdN h)
          simp [proj,hns,hds]
      exact ⟨hzero.ge,fun _=>hzero⟩
    · have he : mass z=0 := by simp [mass,signed,hz]
      exact ⟨he.ge, fun _=>he⟩
  let T := fun z:ℕ×ℕ=>if z.1+z.2=N then |mass z| else 0
  have hT : Summable T := summable_of_ne_finset_zero (s:=Finset.HasAntidiagonal.antidiagonal N) (by
    intro z hz
    exact if_neg (fun h=>hz (Finset.HasAntidiagonal.mem_antidiagonal.mpr h)))
  have hS : Summable mass := (hD.add hT).of_norm_bounded (by
    intro z
    change |mass z|  ≤  D z+T z
    by_cases he:z.1+z.2=N
    · simpa only [T,if_pos he] using (show |mass z| ≤ D z + |mass z| by linarith only [hD0 z])
    rw [show T z=0 from if_neg he,add_zero]
    by_cases hc:N.Coprime (z.1*z.2)
    · rw [(hgood z hc).2 he,abs_zero];exact hD0 z
    exact hbad z hc)
  refine ⟨hS,?_⟩
  have hl : ∀ z,-D z  ≤  mass z := by
    intro z;by_cases hc : N.Coprime (z.1*z.2)
    · linarith only [hD0 z,(hgood z hc).1]
    exact (abs_le.mp (hbad z hc)).1
  have hh := hD.neg.tsum_le_tsum hl hS
  rw [tsum_neg] at hh
  have hden : 0 ≤ (N:ℝ)*N.totient := by positivity
  have hh' := div_le_div_of_nonneg_right hh hden
  rw [neg_div] at hh'
  linarith only [hdb,hh']