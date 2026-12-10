import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.BilinearBudget
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.FarDyadic
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.PowerFiber

namespace KcSqrtLogFar

open Real Filter Finset OAI.Problem337 KcSqrtLogBilinear
open scoped Topology

private theorem fiber_scale {k x z ε C p d : ℝ} (hk : 1 ≤ k) (hx : 1 ≤ x) (hkx : k ≤ x^2)
    (hε : 0 < ε) (hz : z = p-d+ε) (hc : 0 < C)
    (hsmall : C*2^(max z 0) ≤ x^ε) :
    C*(k+1)^z*k^d ≤ x^(3*ε)*k^p := by
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < x := by linarith
  have shift : (k+1)^z ≤ (2:ℝ)^(max z 0)*k^z := by
    by_cases h : 0 ≤ z
    · rw [max_eq_left h, ← mul_rpow (by norm_num) hk0.le]
      exact rpow_le_rpow (by linarith) (by linarith) h
    · rw [max_eq_right (le_of_not_ge h), rpow_zero, one_mul]
      exact rpow_le_rpow_of_nonpos hk0 (by linarith) (le_of_not_ge h)
  have hke : k^ε ≤ x^(2*ε) := by
    have h := rpow_le_rpow hk0.le hkx hε.le
    rwa [← rpow_natCast, ← rpow_mul hx0.le, Nat.cast_ofNat] at h
  calc
    _ ≤ C*((2:ℝ)^(max z 0)*k^z)*k^d := by gcongr
    _ = (C*2^(max z 0))*(k^p*k^ε) := by
      rw [←rpow_add hk0, show p+ε=z+d by linarith, rpow_add hk0]
      ring
    _ ≤ x^ε*(k^p*x^(2*ε)) := by gcongr
    _ = _ := by rw [show 3*ε=ε+2*ε by ring,rpow_add hx0]; ring

private theorem norm_from_budget {S : ℝ} {x ν ε : ℝ} {p : ℕ} (hp : 1 ≤ p)
    (hx : 2 ≤ x) (hbudget : (8+4*(p : ℝ))*ε ≤ ν)
    (htwo : (2:ℝ)^p ≤ x^ε)
    (h : S^p ≤ (2*x)^p * (x^ε*(x^(3*ε))^2) / x^ν) :
    S ≤ x^(1-4*ε) := by
  apply le_of_pow_le_pow_left₀ (Nat.ne_of_gt hp) (rpow_nonneg (by linarith) _)
  have hx0 : 0 < x := by linarith
  calc
    S^p ≤ (2*x)^p * (x^ε*(x^(3*ε))^2) / x^ν := h
    _ ≤ (x^ε*x^p) * (x^ε*(x^(3*ε))^2) / x^ν := by rw [mul_pow]; gcongr
    _ = x^((p : ℝ)+8*ε-ν) := by
      rw [← rpow_natCast x p, ← rpow_natCast (x^(3*ε)) 2, ←rpow_mul hx0.le,
        ←rpow_add hx0, ←rpow_add hx0, ←rpow_add hx0, ←rpow_sub hx0]
      congr 1
      push_cast
      ring
    _ ≤ x^((1-4*ε)*(p : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    _ = (x^(1-4*ε))^p := by rw [rpow_mul hx0.le,rpow_natCast]

private theorem approximant {d N : ℕ} {κ θ : ℝ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    (hκ1 : κ ≤ 1)
    (hoff : offBoxes θ ((N:ℝ)^κ) (2*(N:ℝ)^(κ-d))) :
    ∃ q : ℕ, ∃ a : ℤ, 0 < q ∧ IsCoprime a (q:ℤ) ∧
      |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ (N:ℝ)^κ < q ∧ (q:ℝ) ≤ (N:ℝ)^((d:ℝ)-κ) := by
  let R := ⌊(N:ℝ)^((d:ℝ)-κ)⌋₊
  have hx : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 < (N:ℝ) := by linarith
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hRn : 1 ≤ (N:ℝ)^((d:ℝ)-κ) := one_le_rpow (by linarith) (by linarith)
  have hR : 0 < R := Nat.floor_pos.mpr hRn
  obtain ⟨t, ht, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR
  have hq : 0 < (t.den : ℝ) := Nat.cast_pos.mpr t.pos
  have he : (t.den : ℝ)*(θ-(t:ℝ)) = (t.den:ℝ)*θ - t.num := by
    rw [Rat.cast_def]
    field_simp
  have h1 : (1:ℝ)/((R:ℝ)+1) ≤ 2*(N:ℝ)^(κ-d) := by
    rw [show κ-(d:ℝ) = -((d:ℝ)-κ) by ring, rpow_neg hx0.le]
    exact (one_div_le_one_div_of_le (by positivity) (Nat.lt_floor_add_one _).le).trans
      (by rw [one_div]; linarith [inv_pos.mpr (rpow_pos_of_pos hx0 ((d:ℝ)-κ))])
  have h2 : |(t.den:ℝ)*θ-t.num| ≤ 2*(N:ℝ)^(κ-d) := by
    rw [← he, abs_mul, abs_of_pos hq]
    apply le_trans (mul_le_mul_of_nonneg_left ht hq.le)
    convert h1 using 1
    field_simp
  refine ⟨t.den,t.num,t.pos,?_,?_,?_,(show (t.den:ℝ) ≤ R by exact_mod_cast hden).trans
    (Nat.floor_le (by positivity))⟩
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using t.reduced)
  · rw [← Rat.cast_def]
    apply ht.trans (one_div_le_one_div_of_le (sq_pos_of_pos hq) ?_)
    rw [sq]
    have : (t.den:ℝ) ≤ R := by exact_mod_cast hden
    gcongr
    linarith
  · by_contra! hbad
    exact (not_lt_of_ge h2) (hoff _ t.pos hbad t.num)


private theorem shell_ranges (N U j : ℕ) (hI : (VaughanDyadic.shell U N j).Nonempty)
    (hK : 1 ≤ N/2^j) :
    let M := 2^(j+1)
    let K := N/2^j
    U ≤ M ∧ M ≤ 2*N ∧ K ≤ N ∧ N ≤ M*K ∧ M*K ≤ 2*N := by
  obtain ⟨m,hm⟩ := hI
  obtain ⟨hmU,hmN,hmlo,hmhi⟩ := VaughanDyadic.mem_shell.mp hm
  have hd : 0 < 2^j := by positivity
  have hsmall : 2^j*(N/2^j) ≤ N := Nat.mul_div_le N _
  have hbig : N < 2^j*(N/2^j+1) := Nat.lt_mul_div_succ _ hd
  have hle : N/2^j+1 ≤ 2*(N/2^j) := by omega
  have hupper := Nat.mul_le_mul_left (2^j) hle
  dsimp only
  refine ⟨by omega, ?_,Nat.div_le_self _ _,?_,?_⟩
  · rw [pow_succ]
    omega
  · rw [pow_succ, Nat.mul_assoc]
    exact hbig.le.trans hupper
  · rw [pow_succ]
    nlinarith only [hsmall]

theorem typeII_from_fibers (d : ℕ) (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (s : ℕ) (hs : 1 ≤ s)
    (hfib : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧
      ∀ (m : ℕ) (I : Finset ℕ), I ⊆ Icc 1 m → ∀ u : ℤ,
        (((univ : Finset (TuplePair (↥I) s)).filter (fun z =>
          frequency (fun n : I => ((n.val^d : ℕ) : ℤ)) z = u)).card : ℝ) ≤
            C*((m : ℝ)+1)^(2*(s : ℝ)-d+e)) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → BlockEstimate d κ α := by
  classical
  intro α hα _
  let ν := min α κ
  let P : ℕ := (2*s)*(2*s)
  let ε := ν/(32*((P : ℝ)+1))
  have hν : 0 < ν := lt_min hα hκ
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεeq : ε*(32*((P : ℝ)+1)) = ν := div_mul_cancel₀ _ (by positivity)
  have hεsize : (8+4*(P : ℝ))*ε ≤ ν := by nlinarith [Nat.cast_nonneg P (α:=ℝ)]
  have hP : 1 ≤ P := Nat.mul_pos (by omega) (by omega)
  obtain ⟨C,hC,hF⟩ := hfib ε hε
  let z := 2*(s : ℝ)-d+ε
  let S := 18*(2*(s : ℝ)+1)^2
  have hlarg (c : ℝ) : ∀ᶠ N : ℕ in atTop, c ≤ (N : ℝ)^ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlarg ((2:ℝ)^P), hlarg (C*2^(max z 0)),
    divisor_cap 2 hε, const_log_small (3+2*log 2) 2 hε,
    const_log_small (S*(1+log 2)) (S*d) hε] with N hN htwo hscale hdiv hlog hgrid
  intro U V θ hU hV hoff j _
  let I := VaughanDyadic.shell U N j
  let K := N/2^j
  let M := 2^(j+1)
  let J := Ioc V K
  let x : ℝ := N
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  by_cases hI : I.Nonempty
  · by_cases hJ : J.Nonempty
    · obtain ⟨n,hn⟩ := hJ
      obtain ⟨hnV,hnK⟩ := mem_Ioc.mp hn
      have hK : 1 ≤ K := by omega
      obtain ⟨hUM,hM2,hKN,hMK,hMK2⟩ := shell_ranges N U j hI hK
      have hM : 1 ≤ M := Nat.one_le_pow (j+1) 2 (by decide)
      have hMK' : x ≤ (M:ℝ)*K := by dsimp only [x,M,K]; exact_mod_cast hMK
      have hMK2' : (M:ℝ)*K ≤ 2*x := by dsimp only [x,M,K]; exact_mod_cast hMK2
      have hlow : x^ν ≤ x^α := rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _)
      have hMKlo (v : ℕ) (h1 : x^ν ≤ v) : x^ν ≤ (v:ℝ)^d := by
        have hv1 : (1:ℝ) ≤ v := (one_le_rpow hx1 hν.le).trans h1
        refine h1.trans ?_
        simpa only [pow_one] using pow_le_pow_right₀ hv1 (show 1 ≤ d by omega)
      have hHM := hMKlo M (hlow.trans (hU.trans (by exact_mod_cast hUM)))
      have hHK := hMKlo K (hlow.trans (hV.trans (by exact_mod_cast hnV.le.trans hnK)))
      obtain ⟨q,r,hq,hcop,hrat,hqlo,hqhi⟩ := approximant hd hN hκ1 hoff
      have hνκ : ν ≤ κ := min_le_right _ _
      have hHq := (rpow_le_rpow_of_exponent_le hx1 hνκ).trans hqlo.le
      have hlarge : (q:ℝ)*x^ν ≤ (M:ℝ)^d*(K:ℝ)^d := by
        calc
          _ ≤ x^((d:ℝ)-κ)*x^κ := mul_le_mul hqhi
              (rpow_le_rpow_of_exponent_le hx1 hνκ) (rpow_nonneg hx0.le _) (rpow_nonneg hx0.le _)
          _ = x^d := by rw [←rpow_add hx0,sub_add_cancel,rpow_natCast]
          _ ≤ _ := (pow_le_pow_left₀ hx0.le hMK' d).trans_eq (mul_pow _ _ _)
      have hcap (L : ℕ) (h1 : 1 ≤ L) (h2 : L ≤ 2*N) :
          (C*((L:ℝ)+1)^z)*(L:ℝ)^d ≤ x^(3*ε)*(L:ℝ)^(2*s) := by
        rw [← rpow_natCast (L:ℝ) d, ← rpow_natCast (L:ℝ) (2*s)]
        apply fiber_scale (by exact_mod_cast h1) hx1 _ hε _ hC hscale
        · have : (L:ℝ) ≤ 2*x := by dsimp only [x]; exact_mod_cast h2
          nlinarith
        · dsimp only [z]; push_cast; ring
      let A := C*((K:ℝ)+1)^z
      let B := C*((M:ℝ)+1)^z
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have hB : 0 ≤ B := by dsimp [B]; positivity
      have hnum := budget_normalized hs hM hK hq hA hB (rpow_nonneg hx0.le (3*ε))
        (rpow_pos_of_pos hx0 ν) hHq hHM hHK hlarge (hcap K hK (by omega)) (hcap M hM hM2)
      have hIq : I ⊆ Icc 1 M := fun m hm => by
        have H := VaughanDyadic.mem_shell.mp hm
        exact mem_Icc.mpr ⟨by omega,H.2.2.2.le⟩
      have hJq : J ⊆ Icc 1 K := fun n hn => mem_Icc.mpr ⟨by have := (mem_Ioc.mp hn).1; omega,
        (mem_Ioc.mp hn).2⟩
      have hqNd : (q:ℝ) ≤ x^d := by
        rw [← rpow_natCast]
        exact hqhi.trans (rpow_le_rpow_of_exponent_le hx1 (by linarith))
      have hlogq : S*(1+log (2*(q:ℝ))) ≤ x^ε := by
        have hle := log_le_log (by positivity : 0 < 2*(q:ℝ))
          (mul_le_mul_of_nonneg_left hqNd (by norm_num : (0:ℝ) ≤ 2))
        rw [log_mul (by norm_num) (pow_pos hx0 _).ne', log_pow] at hle
        have hs0 : 0 ≤ S := by dsimp [S]; positivity
        have := mul_le_mul_of_nonneg_left hle hs0
        dsimp only [x] at *
        linarith
      have hrect (a b : ℕ → ℂ) (ha : ∀ m ∈ I, ‖a m‖ ≤ 1) (hb : ∀ n ∈ J, ‖b n‖ ≤ 1) :
          ‖∑ m ∈ I, a m*∑ n ∈ J,b n*monomial d θ (m*n)‖ ≤ x^(1-4*ε) := by
        have h := power_rectangle d s M K q hs hq I J hIq hJq θ r hcop hrat A B hA hB
          (hF K J hJq) (hF M I hIq) a b ha hb
        apply norm_from_budget hP hx hεsize htwo
        refine (h.trans hnum).trans ?_
        have hl0 : 0 ≤ log (2*(q:ℝ)) := log_nonneg (by
          have : (1:ℝ) ≤ q := by exact_mod_cast hq
          linarith)
        gcongr
      have hco (m : ℕ) (hm : m ∈ I) : |Vaughan.typeIICoefficient U m| ≤ x^ε := by
        obtain ⟨h1,h2,-,-⟩ := VaughanDyadic.mem_shell.mp hm
        have hu := hdiv m (by omega) (by simpa only [Nat.reduceSub,pow_one] using h2)
        exact (Vaughan.abs_typeIICoefficient_le_divisors_card U m).trans
          ((show (m.divisors.card:ℝ) ≤ ⌊x^ε⌋₊ by exact_mod_cast hu).trans (Nat.floor_le (by positivity)))
      have hcoeflog : log x ≤ x^ε := by
        have := log_nonneg hx1
        have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
        linarith
      have hcut : 3+2*log ((K+1:ℕ):ℝ) ≤ x^ε := by
        have hh : (K:ℝ) ≤ x := by dsimp only [K,x]; exact_mod_cast hKN
        have hh' : (K:ℝ)+1 ≤ 2*x := by linarith
        have hl := log_le_log (by positivity : 0 < (K:ℝ)+1) hh'
        rw [log_mul (by norm_num) hx0.ne'] at hl
        push_cast
        linarith
      have h := vaughan_block N U V j d θ (x^ε) (x^ε) (x^(1-4*ε))
        (rpow_pos_of_pos hx0 _) (rpow_pos_of_pos hx0 _) (rpow_nonneg hx0.le _)
        hco hcoeflog hrect
      refine h.trans ?_
      calc _ ≤ x^ε*(x^ε*x^ε*x^(1-4*ε)) :=
              mul_le_mul_of_nonneg_right hcut (by positivity)
           _ = x^(1-ε) := by rw [← rpow_add hx0, ←rpow_add hx0, ←rpow_add hx0]; congr 1; ring
    · have h0 := Finset.not_nonempty_iff_eq_empty.mp hJ
      change Ioc V (N/2^j) = ∅ at h0
      simp only [Vaughan.typeIIBlock,VaughanDyadic.block,h0,sum_empty,sum_const_zero,norm_zero]
      exact rpow_nonneg hx0.le _
  · have h0 := Finset.not_nonempty_iff_eq_empty.mp hI
    change VaughanDyadic.shell U N j = ∅ at h0
    simp only [Vaughan.typeIIBlock,VaughanDyadic.block,h0,sum_empty,norm_zero]
    exact rpow_nonneg hx0.le _

theorem all_blocks (d : ℕ) (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∀ α : ℝ, 0 < α → α ≤ 1 → BlockEstimate d κ α := by
  obtain ⟨s,hs,hF⟩ := KcSqrtLogFiber.power_difference_bound d hd
  exact typeII_from_fibers d hd hκ hκ1 s hs hF

end KcSqrtLogFar
