import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

private theorem local_shift_bound : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ K * (rad (x*y*(x+y)) : ℝ) ^ (1+ε)) →
    ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N % 4 = 2 →
      4 * (rad N : ℝ) ≤ (N : ℝ) ^ (1/4 : ℝ) →
      ∀ k : ℕ, 1 ≤ k → 2^(k+2) ≤ N →
        (N : ℝ) ^ ((3/4 : ℝ)-δ) ≤ (rad (N/2 - 2^k) : ℝ)) := by
  classical
  dsimp
  intro habc δ hδ
  let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
  obtain ⟨K, hK, hABC⟩ := habc (δ/2) (by positivity)
  have ht : Filter.Tendsto (fun n : ℕ => (n:ℝ) ^ (δ/2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < δ/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (ht.eventually_gt_atTop (2*K))
  refine ⟨max 4 R, ?_⟩
  intro N hN hmod hrad k hk hpow
  let u := N/2
  let x := 2^k
  let y := u-x
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hu : Odd u := by
    change Odd (N/2)
    rw [Nat.odd_iff]
    omega
  have h2u : 2*u = N := by dsimp [u]; omega
  have hx : 0 < x := by dsimp [x]; positivity
  have hxlt : x < u := by
    rw [pow_add] at hpow
    norm_num at hpow
    change x*4 ≤ N at hpow
    omega
  have hy : 0 < y := Nat.sub_pos_of_lt hxlt
  have hsum : x + y = u := by dsimp [y]; omega
  have hup : 0 < u := by omega
  have hxu : x.Coprime u := (hu.coprime_two_right.pow_right k).symm
  have hxy : x.Coprime y := by
    apply Nat.coprime_self_add_right.mp
    rw [hsum]
    exact hxu
  have hyu : y.Coprime u := by
    rw [← hsum, Nat.coprime_add_self_right]
    exact hxy.symm
  have hxyu : (x*y).Coprime u := hxu.mul_left hyu
  have hmul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) : rad (a*b) = rad a * rad b := by
    dsimp [rad]
    rw [Nat.primeFactors_mul ha.ne' hb.ne', Finset.prod_union hc.disjoint_primeFactors]
  have htwo : rad 2 = 2 := by norm_num [rad]
  have hrx : rad x = 2 := by
    dsimp [rad, x]
    rw [Nat.primeFactors_prime_pow (by omega : k ≠ 0) Nat.prime_two]
    simp
  have hrN : rad N = 2 * rad u := by
    rw [← h2u, hmul 2 u (by decide) hup hu.coprime_two_left, htwo]
  have hrprod : rad (x*y*(x+y)) = rad N * rad y := by
    rw [hsum, hmul (x*y) u (Nat.mul_pos hx hy) hup hxyu,
      hmul x y hx hy hxy, hrx, hrN]
    ring
  have hmain := hABC x y hx hy hxy
  change ((x+y : ℕ):ℝ) ≤ K * (rad (x*y*(x+y)):ℝ) ^ (1+δ/2) at hmain
  rw [hsum] at hmain
  have hcast : (u:ℝ) = (N:ℝ)/2 := by
    have h := congrArg (fun a : ℕ => (a:ℝ)) h2u
    push_cast at h
    linarith
  rw [hcast] at hmain
  change 4*(rad N:ℝ) ≤ (N:ℝ) ^ (1/4:ℝ) at hrad
  change (N:ℝ) ^ ((3/4:ℝ)-δ) ≤ (rad y:ℝ)
  by_contra hbad
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hNge : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  have hrNle : (rad N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by
    have : 0 ≤ (rad N:ℝ) := by positivity
    linarith
  have hprod : (rad (x*y*(x+y)):ℝ) ≤ (N:ℝ)^(1-δ) := by
    rw [hrprod, Nat.cast_mul, show (1-δ:ℝ) = 1/4+(3/4-δ) by ring, Real.rpow_add hNpos]
    exact mul_le_mul hrNle (le_of_lt (lt_of_not_ge hbad)) (by positivity) (by positivity)
  have hpowle : (rad (x*y*(x+y)):ℝ)^(1+δ/2) ≤ (N:ℝ)^(1-δ/2) := by
    calc
      _ ≤ ((N:ℝ)^(1-δ))^(1+δ/2) := Real.rpow_le_rpow (by positivity) hprod (by positivity)
      _ = (N:ℝ)^((1-δ)*(1+δ/2)) := (Real.rpow_mul hNpos.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNge (by nlinarith [sq_nonneg δ])
  rw [hsum] at hpowle
  have hupper : (N:ℝ)/2 ≤ K*(N:ℝ)^(1-δ/2) := hmain.trans (mul_le_mul_of_nonneg_left hpowle hK.le)
  have hlarge := hR N (le_trans (le_max_right _ _) hN)
  have hW : 0 < (N:ℝ)^(1-δ/2) := Real.rpow_pos_of_pos hNpos _
  have hstrict := mul_lt_mul_of_pos_right hlarge hW
  have hcombine : (N:ℝ)^(δ/2) * (N:ℝ)^(1-δ/2) = N := by
    rw [← Real.rpow_add hNpos]
    convert Real.rpow_one (N:ℝ) using 2 <;> ring
  rw [hcombine] at hstrict
  linarith


private theorem local_period : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    ∀ (u P : ℕ) (E : Finset ℕ), Odd u → 0 < P →
      (∀ k ∈ E, 1 ≤ k ∧ 2^k < u) →
      (∀ i ∈ E, ∀ j ∈ E, i < j → j-i ∣ P) →
      ((∀ i ∈ E, ∀ j ∈ E, i ≠ j → Nat.gcd (u-2^i) (u-2^j) ∣ 2^P-1) ∧
        (2^P-1 ∣ u → rad (∏ k ∈ E, (u-2^k)) = ∏ k ∈ E, rad (u-2^k)))) := by
  classical
  dsimp
  intro u P E hu hP hE hperiod
  have hodd (k : ℕ) (hk : k ∈ E) : Odd (u - 2^k) := by
    exact Nat.Odd.sub_even (hE k hk).2.le hu (even_two.pow_of_ne_zero (by have := (hE k hk).1; omega))
  have hordered (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) :
      Nat.gcd (u-2^i) (u-2^j) ∣ 2^P-1 := by
    let d := Nat.gcd (u-2^i) (u-2^j)
    have hd₁ : d ∣ u-2^i := Nat.gcd_dvd_left _ _
    have hd₂ : d ∣ u-2^j := Nat.gcd_dvd_right _ _
    have hdp : Odd d := (hodd i hi).of_dvd_nat hd₁
    have hcop : d.Coprime (2^i) := hdp.coprime_two_right.pow_right _
    have hle : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) hij.le
    have hsub : (u-2^i)-(u-2^j) = 2^j-2^i := by
      have hiu := (hE i hi).2
      have hju := (hE j hj).2
      omega
    have hpow : (2:ℕ)^j = 2^i * 2^(j-i) := by
      rw [← pow_add, Nat.add_sub_of_le hij.le]
    have hf : (2:ℕ)^j - 2^i = 2^i * (2^(j-i)-1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← hpow]
    have hd : d ∣ 2^i * (2^(j-i)-1) := by
      rw [← hf, ← hsub]
      exact Nat.dvd_sub hd₁ hd₂
    have hd' : d ∣ 2^(j-i)-1 := hcop.dvd_of_dvd_mul_left hd
    exact dvd_trans hd' ((Nat.pow_sub_one_dvd_pow_sub_one_iff (by decide : 1 < (2:ℕ))).mpr (hperiod i hi j hj hij))
  have hall (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j) :
      Nat.gcd (u-2^i) (u-2^j) ∣ 2^P-1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hordered i j hi hj h
    · rw [Nat.gcd_comm]
      exact hordered j i hj hi h
  refine ⟨fun i hi j hj hne => hall i j hi hj hne, ?_⟩
  intro hdiv
  have hpair (i j : ℕ) (hi : i ∈ E) (hj : j ∈ E) (hne : i ≠ j) :
      (u-2^i).Coprime (u-2^j) := by
    let d := Nat.gcd (u-2^i) (u-2^j)
    have hd₁ : d ∣ u-2^i := Nat.gcd_dvd_left _ _
    have hdu : d ∣ u := dvd_trans (hall i j hi hj hne) hdiv
    have hdodd : Odd d := (hodd i hi).of_dvd_nat hd₁
    have hcop : d.Coprime (2^i) := hdodd.coprime_two_right.pow_right _
    have hd₂ : d ∣ 2^i := (Nat.dvd_sub_iff_right (hE i hi).2.le hdu).mp hd₁
    change d = 1
    have hd : d ∣ Nat.gcd d (2^i) := Nat.dvd_gcd (dvd_refl d) hd₂
    rw [show Nat.gcd d (2^i) = 1 from hcop] at hd
    exact Nat.dvd_one.mp hd
  have hnonzero (i : ℕ) (hi : i ∈ E) : u-2^i ≠ 0 := Nat.sub_ne_zero_of_lt (hE i hi).2
  have hprod : ∀ s : Finset ℕ, s ⊆ E →
      (∏ k ∈ s, (u-2^k)).primeFactors.prod (fun p => p) =
      ∏ k ∈ s, (u-2^k).primeFactors.prod (fun p => p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro hs
      have hae : a ∈ E := hs (Finset.mem_insert_self a s)
      have hse : s ⊆ E := fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hc : (u-2^a).Coprime (∏ k ∈ s, (u-2^k)) :=
        Nat.Coprime.prod_right fun k hk => hpair a k hae (hse hk) (by intro e; subst k; exact ha hk)
      have hn : (∏ k ∈ s, (u-2^k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk => hnonzero k (hse hk)
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.primeFactors_mul (hnonzero a hae) hn,
        Finset.prod_union hc.disjoint_primeFactors, ih hse]
  exact hprod E (fun _ h => h)


theorem Conjectures.Goldbach.LinnikAbcManyQuadraticShifts : (by
  classical
  exact
    let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
    let sf : ℕ → ℕ := fun n =>
      (n.primeFactors.filter (fun p => Odd (n.factorization p))).prod (fun p => p)
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℕ,
      0 < x → 0 < y → Nat.Coprime x y →
        ((x+y : ℕ) : ℝ) ≤ C * (rad (x*y*(x+y)) : ℝ)^(1+ε)) →
    ∀ J : ℕ, 1 ≤ J → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      let u := (2^(Nat.factorial J)-1)*3^j
      let N := 2*u
      (∀ k ∈ Finset.Icc 1 J, 1 < sf (u-2^k)) ∧
      (∀ M : ℕ, 0 < M → (∀ k ∈ Finset.Icc 1 J, sf (u-2^k) ∣ M) → N^J ≤ M^3)) := by
  classical
  dsimp
  intro habc J hJ
  let rad : ℕ → ℕ := fun n => n.primeFactors.prod (fun p => p)
  let sf : ℕ → ℕ := fun n => (n.primeFactors.filter (fun p => Odd (n.factorization p))).prod (fun p => p)
  obtain ⟨N₀, hN₀⟩ := local_shift_bound habc (1/12:ℝ) (by norm_num)
  let P := Nat.factorial J
  let D := 2^P-1
  have hP : 0 < P := Nat.factorial_pos J
  have hD : 0 < D := by dsimp [D]; have := Nat.one_lt_pow hP.ne' (by decide : 1 < (2:ℕ)); omega
  have hDodd : Odd D := by
    dsimp [D]
    have hp : 0 < (2:ℕ)^P := by positivity
    exact Nat.Even.sub_odd (by omega) (even_two.pow_of_ne_zero hP.ne') (by decide)
  have hbound : Filter.Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp tendsto_natCast_atTop_atTop
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hbound.eventually_ge_atTop (4*(rad (2*D*3):ℝ)))
  refine ⟨max 1 (max R (max N₀ (max 4 (2^(J+2))))), ?_⟩
  intro j hj
  let u := D*3^j
  let N := 2*u
  change (∀ k ∈ Finset.Icc 1 J, 1 < sf (u-2^k)) ∧
      (∀ M : ℕ, 0 < M → (∀ k ∈ Finset.Icc 1 J, sf (u-2^k) ∣ M) → N^J ≤ M^3)
  have hj1 : 1 ≤ j := le_trans (le_max_left _ _) hj
  have h3 (i : ℕ) : i ≤ (3:ℕ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hp : 0 < (3:ℕ)^i := by positivity
      omega
  have hjN : j ≤ N := by
    calc j ≤ 3^j := h3 j
         _ ≤ D*3^j := by exact Nat.le_mul_of_pos_left _ hD
         _ ≤ N := by dsimp [N,u]; omega
  have hL : max R (max N₀ (max 4 (2^(J+2)))) ≤ N := le_trans (le_trans (le_max_right _ _) hj) hjN
  have hNR : R ≤ N := le_trans (le_max_left _ _) hL
  have hN₁ : N₀ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hN₄ : 4 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hNJ : 2^(J+2) ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL))
  have hu : Odd u := hDodd.mul ((by decide : Odd (3:ℕ)).pow)
  have hNmod : N % 4 = 2 := by
    obtain ⟨t, ht⟩ := hu
    dsimp [N]
    omega
  have hradN : rad N = rad (2*D*3) := by
    dsimp [rad,N,u]
    rw [← mul_assoc, Nat.primeFactors_mul (by positivity : 2*D≠0) (by positivity : 3^j≠0),
      Nat.primeFactors_mul (by positivity : 2*D≠0) (by decide : (3:ℕ)≠0),
      Nat.primeFactors_prime_pow (by omega : j≠0) Nat.prime_three, Nat.prime_three.primeFactors]
  have hrad : 4*(rad N:ℝ) ≤ (N:ℝ)^(1/4:ℝ) := by rw [hradN]; exact hR N hNR
  let E := Finset.Icc 1 J
  have hpow (k : ℕ) (hk : k∈E) : 1≤k ∧ 2^(k+2)≤N := by
    have h := Finset.mem_Icc.mp hk
    exact ⟨h.1, le_trans (Nat.pow_le_pow_right (by decide) (by omega : k+2≤J+2)) hNJ⟩
  have hlt (k : ℕ) (hk : k∈E) : 2^k<u := by
    have h := (hpow k hk).2
    rw [pow_add] at h
    norm_num at h
    change (2:ℕ)^k*4≤2*u at h
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  have hperiod : ∀ i∈E, ∀ l∈E, i<l → l-i∣P := by
    intro i hi l hl hil
    exact Nat.dvd_factorial (by omega) (by have := (Finset.mem_Icc.mp hl).2; omega)
  have hcommon := (local_period u P E hu hP (fun k hk => ⟨(hpow k hk).1,hlt k hk⟩) hperiod).1
  have hpair (i l : ℕ) (hi : i∈E) (hl : l∈E) (hne : i≠l) : (u-2^i).Coprime (u-2^l) := by
    let d := Nat.gcd (u-2^i) (u-2^l)
    have hdu : d∣u := dvd_trans (hcommon i hi l hl hne) (dvd_mul_right D (3^j))
    have hd₁ : d∣u-2^i := Nat.gcd_dvd_left _ _
    have hod : Odd (u-2^i) := Nat.Odd.sub_even (hlt i hi).le hu (even_two.pow_of_ne_zero (by have := (hpow i hi).1; omega))
    have hcop : d.Coprime (2^i) := (hod.of_dvd_nat hd₁).coprime_two_right.pow_right _
    have hd₂ : d∣2^i := (Nat.dvd_sub_iff_right (hlt i hi).le hdu).mp hd₁
    change d=1
    have hd : d∣Nat.gcd d (2^i) := Nat.dvd_gcd (dvd_refl d) hd₂
    rw [show Nat.gcd d (2^i) = 1 from hcop] at hd
    exact Nat.dvd_one.mp hd
  have hsfdvd (m : ℕ) : sf m ∣ m := by
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd m)
  have hsf (m : ℕ) (hm : m≠0) : (rad m)^2 ≤ sf m*m := by
    dsimp [rad,sf]
    calc
      (∏ p ∈ m.primeFactors, p)^2 = ∏ p ∈ m.primeFactors, p^2 := by rw [Finset.prod_pow]
      _ ≤ ∏ p ∈ m.primeFactors, (if Odd (m.factorization p) then p else 1)*p^(m.factorization p) := by
        apply Finset.prod_le_prod
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have he : 0 < m.factorization p := hprime.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
        by_cases ho : Odd (m.factorization p)
        · rw [if_pos ho]
          calc p^2 = p*p^1 := by ring
               _ ≤ p*p^(m.factorization p) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hprime.pos he)
        · rw [if_neg ho, one_mul]
          have he2 : 2≤m.factorization p := by
            obtain ⟨z,hz⟩ := Nat.not_odd_iff_even.mp ho
            omega
          exact Nat.pow_le_pow_right hprime.pos he2
      _ = _ := by rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Nat.prod_primeFactors_pow_factorization hm]
  have hsf3 (k : ℕ) (hk : k∈E) : N ≤ (sf (u-2^k))^3 := by
    let m := u-2^k
    have hm : 0<m := Nat.sub_pos_of_lt (hlt k hk)
    have hmN : m≤N := (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ (by decide : 0<(2:ℕ)))
    have hhalf : N/2=u := by dsimp [N]; omega
    have hr := hN₀ N hN₁ hNmod hrad k (hpow k hk).1 (hpow k hk).2
    change (N:ℝ)^((3/4:ℝ)-1/12) ≤ (rad (N/2-2^k):ℝ) at hr
    rw [hhalf, show (3/4:ℝ)-1/12=2/3 by norm_num] at hr
    have hNpos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
    have hrad3 : N^2 ≤ (rad m)^3 := by
      have h := pow_le_pow_left₀ (by positivity : 0≤(N:ℝ)^(2/3:ℝ)) hr 3
      have hpow' : ((N:ℝ)^(2/3:ℝ))^3 = (N:ℝ)^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
      rw [hpow'] at h
      exact_mod_cast h
    have hA : N^4 ≤ (rad m)^6 := by
      calc N^4 = (N^2)^2 := by ring
           _ ≤ ((rad m)^3)^2 := Nat.pow_le_pow_left hrad3 2
           _ = (rad m)^6 := by ring
    have hB : (rad m)^6 ≤ (sf m)^3*N^3 := by
      calc (rad m)^6 = ((rad m)^2)^3 := by ring
           _ ≤ (sf m*m)^3 := Nat.pow_le_pow_left (hsf m hm.ne') 3
           _ = (sf m)^3*m^3 := by rw [mul_pow]
           _ ≤ (sf m)^3*N^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmN 3)
    have hc : N*N^3 ≤ (sf m)^3*N^3 := by
      calc N*N^3 = N^4 := by ring
           _ ≤ _ := hA.trans hB
    exact (Nat.mul_le_mul_right_iff (by positivity : 0<N^3)).mp hc
  refine ⟨?_, ?_⟩
  · intro k hk
    have h := hsf3 k hk
    by_contra hn
    have hb : (sf (u-2^k))^3≤1^3 := Nat.pow_le_pow_left (by omega) 3
    omega
  · intro M hM hMdvd
    have hpairSf (i l : ℕ) (hi : i∈E) (hl : l∈E) (hne : i≠l) : (sf (u-2^i)).Coprime (sf (u-2^l)) :=
      (hpair i l hi hl hne).of_dvd (hsfdvd _) (hsfdvd _)
    have hdprod : ∀ s : Finset ℕ, s⊆E → (∏ k∈s, sf (u-2^k))∣M := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        intro hs
        have hae : a∈E := hs (Finset.mem_insert_self a s)
        have hse : s⊆E := fun k hk => hs (Finset.mem_insert_of_mem hk)
        have hc : (sf (u-2^a)).Coprime (∏ k∈s, sf (u-2^k)) :=
          Nat.Coprime.prod_right fun k hk => hpairSf a k hae (hse hk) (by intro e; subst k; exact ha hk)
        rw [Finset.prod_insert ha]
        exact hc.mul_dvd_of_dvd_of_dvd (hMdvd a hae) (ih hse)
    have hp : (∏ k∈E, sf (u-2^k))≤M := Nat.le_of_dvd hM (hdprod E (fun _ h => h))
    have hcard : E.card=J := by simp [E]
    calc N^J = ∏ k∈E, N := by rw [Finset.prod_const, hcard]
         _ ≤ ∏ k∈E, (sf (u-2^k))^3 := Finset.prod_le_prod hsf3
         _ = (∏ k∈E, sf (u-2^k))^3 := Finset.prod_pow _ _ _
         _ ≤ M^3 := Nat.pow_le_pow_left hp 3
