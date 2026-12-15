import Conjectures.Goldbach.PcSphericalMeanSquare.BaseBwShiftSingularMoments

namespace SphMS
/- Uses quietsmile's BW.avg (596792e25). We count the large prime factors
   separately so that the number of exceptional primes is independent of b. -/
noncomputable section
namespace UniformPC
open BW Finset Real

def large (b K : ℕ) (z : ℤ) := z.natAbs.primeFactors.filter fun p => max b (2*K) < p
def small (b K : ℕ) (z : ℤ) := z.natAbs.primeFactors.filter fun p => p ≤ max b (2*K)

lemma sizeBig {b m d : ℕ} (hb : 2 ≤ b) (hm : m ≤ b^d) :
    (m.primeFactors.filter (b < ·)).card ≤ d := by
  by_cases h : m = 0
  · simp [h]
  let T := m.primeFactors.filter (b < ·)
  apply (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp
  calc
    b ^ T.card = ∏ _i ∈ T, b := by simp
    _ ≤ ∏ i ∈ T, i := prod_le_prod fun i hi => (mem_filter.mp hi).2.le
    _ ≤ m := Nat.le_of_dvd (by omega) ((prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
       (Nat.prod_primeFactors_dvd _))
    _ ≤ b^d := hm

lemma packed {U : Finset ℕ} {N k : ℕ} (sub : U ⊆ range N) (hk : 1 ≤ k) (hn : k ≤ N)
    (hp : 2*N < U.card*k) :
    ∃ i ∈ U, ∃ j ∈ U, i < j ∧ j-i ≤ k := by
  by_contra! h
  have aux (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (e : i/k=j/k) (lt : i<j) : False := by
    have h1 := Nat.mod_add_div i k
    have h2 := Nat.mod_add_div j k
    rw [e] at h1
    have := Nat.mod_lt j (by omega : 0 < k)
    have := h i hi j hj lt
    omega
  have inj : Set.InjOn (fun i => i/k) U := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt (aux j i hj hi he.symm)) (le_of_not_gt (aux i j hi hj he))
  have hcard : U.card ≤ (range (N/k+1)).card := by
    apply card_le_card_of_injOn _ _ inj
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (sub hj)).le))
  rw [card_range] at hcard
  have hm := Nat.mul_le_mul_right k hcard
  rw [add_mul, one_mul] at hm
  have := Nat.div_mul_le_self N k
  omega

set_option maxHeartbeats 800000 in
lemma bigHot {b K n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range n)
    (d u : ℤ) (hu : 0 < u.natAbs) (hu' : u.natAbs ≤ 2*K)
    (F : ℕ → Finset ℕ) (hf : ∀ j, F j = large b K (d + u * (b:ℤ)^j))
    (hz : ∀ j ∈ S, (d + u * (b:ℤ)^j).natAbs ≤ 2*b^n)
    (k : ℕ) (hk : 1 ≤ k) : (hot S F (2*n) k).card ≤ 2*k^2 := by
  have hs' : S.card ≤ n := by simpa using card_le_card hs
  by_cases h : n ≤ k
  · refine (card_filter_le ..).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _j ∈ S, (k+1) := by
        refine sum_le_sum fun i hi => ?_
        rw [hf]
        refine (card_le_card (show large b K (d + u * (b:ℤ)^i) ⊆
            (d + u * (b:ℤ)^i).natAbs.primeFactors.filter (b < ·) from
          fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,
            lt_of_le_of_lt (le_max_left _ _) (mem_filter.mp hp).2⟩)).trans ?_
        apply sizeBig hb
        rw [pow_succ,mul_comm (b^k)]
        exact (hz i hi).trans (Nat.mul_le_mul hb (Nat.pow_le_pow_right (by omega) h))
      _ = S.card * (k+1) := by simp
      _ ≤ k * (k+k) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  let T := (Icc 1 k).biUnion fun i => (b^i-1).primeFactors.filter (b < ·)
  have ht : T.card ≤ k*k := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i ∈ Icc 1 k, k := by
        apply sum_le_sum
        intro i hi
        exact sizeBig hb ((Nat.sub_le ..).trans
          (Nat.pow_le_pow_right (by omega) (mem_Icc.mp hi).2))
      _ = _ := by simp
  have sub : hot S F (2*n) k ⊆ T := by
    intro p hp
    obtain ⟨_,hc⟩ := mem_filter.mp hp
    obtain ⟨i,hi,j,hj,lt,le⟩ := packed ((filter_subset (fun j => p ∈ F j) S).trans hs)
      hk (by omega) hc
    have fi := (mem_filter.mp hi).2
    have fj := (mem_filter.mp hj).2
    rw [hf] at fi fj
    obtain ⟨pi,big⟩ := mem_filter.mp fi
    have pr := Nat.prime_of_mem_primeFactors pi
    have dv := dvd_sub (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (mem_filter.mp fj).1))
      (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors pi))
    rw [show d + u * (b:ℤ)^j - (d + u * (b:ℤ)^i) =
        u * (b:ℤ)^i * ((b:ℤ)^(j-i)-1) by
          conv => lhs; lhs; rhs; rhs; rw [← Nat.add_sub_of_le lt.le, pow_add]
          ring] at dv
    have pd := Nat.prime_iff_prime_int.mp pr
    rcases pd.dvd_or_dvd dv with hx | hx
    · rcases pd.dvd_or_dvd hx with hy | hy
      · have := Nat.le_of_dvd hu (Int.natCast_dvd.mp hy)
        omega
      · have := Nat.le_of_dvd (by omega : 0 < b) (Int.natCast_dvd_natCast.mp (pd.dvd_of_dvd_pow hy))
        omega
    refine mem_biUnion.mpr ⟨j-i, mem_Icc.mpr ⟨by omega,le⟩,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,?_,?_⟩,by omega⟩⟩
    · apply Int.natCast_dvd_natCast.mp
      rw [Int.ofNat_sub (by exact Nat.one_le_pow _ _ (by omega) : 1 ≤ b^(j-i)), Int.natCast_pow, Int.natCast_one]
      exact hx
    · have : 1 < b^(j-i) := one_lt_pow₀ (by omega) (by omega)
      omega
  have := (card_le_card sub).trans ht
  nlinarith
end UniformPC

noncomputable section
namespace UniformPC
open BW Finset Real
def val (K t : ℕ) : ℤ := (t:ℤ) - K

lemma smallHot {b K e B : ℕ}
    (ass : max b (2*K)+1 ≤ B ∨
      (b.Prime ∧ e=2 ∧ b/100 ≤ K ∧ K ≤ b/50 ∧ 301 ≤ B))
    (d : ℤ) (j : ℕ) (F : ℕ → Finset ℕ)
    (hf : ∀ t, F t = small b K (d + (e:ℤ)*val K t*(b:ℤ)^j))
    (k : ℕ) (hk : 1 ≤ k) :
    (hot (range (2*K+1)) F (2*(2*K+1)) k).card ≤ B*k^2 := by
  have sub : hot (range (2*K+1)) F (2*(2*K+1)) k ⊆ range (max b (2*K)+1) := by
    intro p hp
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    rw [hf] at ht
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
  have sz := card_le_card sub
  rw [card_range] at sz
  have k2 : 1 ≤ k^2 := one_le_pow₀ hk
  rcases ass with h|⟨pr,rfl,l,u,v⟩
  · exact le_trans (sz.trans h) (Nat.le_mul_of_pos_right _ k2)
  by_cases h : 2*K+1 < k
  · have hk' : k ≤ k^2 := Nat.le_self_pow (by decide) k
    exact sz.trans (le_trans (by omega) (Nat.mul_le_mul_right (k^2) v))
  have incl : hot (range (2*K+1)) F (2*(2*K+1)) k ⊆ insert b (range (k+3)) := by
    intro p hp
    by_cases pb : p = b
    · exact mem_insert.mpr (Or.inl pb)
    apply mem_insert_of_mem
    rw [mem_range]
    by_contra! hpk
    obtain ⟨i,hi,t,ht,hlt,hgap⟩ := packed
      (filter_subset (fun t => p ∈ F t) (range (2*K+1))) hk (by omega) (mem_filter.mp hp).2
    have fi := (mem_filter.mp hi).2
    have ft := (mem_filter.mp ht).2
    rw [hf] at fi ft
    have pi := (mem_filter.mp fi).1
    have pp := Nat.prime_of_mem_primeFactors pi
    have dvd := dvd_sub (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors (mem_filter.mp ft).1))
      (Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors pi))
    rw [show d + ((2:ℕ):ℤ)*val K t*(b:ℤ)^j - (d + ((2:ℕ):ℤ)*val K i*(b:ℤ)^j) =
      ((2:ℕ):ℤ)*((↑(t-i):ℤ))*(b:ℤ)^j by
        rw [Int.ofNat_sub hlt.le]; unfold val; ring] at dvd
    have pd := Nat.prime_iff_prime_int.mp pp
    rcases pd.dvd_or_dvd dvd with h1|h1
    · rcases pd.dvd_or_dvd h1 with h2|h2
      · have := Nat.le_of_dvd (show 0 < 2 by decide) (Int.natCast_dvd_natCast.mp h2)
        omega
      · have := Nat.le_of_dvd (show 0 < t-i by omega) (Int.natCast_dvd_natCast.mp h2)
        omega
    exact pb ((Nat.prime_dvd_prime_iff_eq pp pr).mp
      (Int.natCast_dvd_natCast.mp (pd.dvd_of_dvd_pow h1)))
  have fin := (card_le_card incl).trans (card_insert_le _ _)
  rw [card_range] at fin
  have hk' : k ≤ k^2 := Nat.le_self_pow (by decide) k
  exact fin.trans (by nlinarith [Nat.mul_le_mul_right (k^2) v])

def sing (z : ℤ) : ℝ := if z = 0 then 0 else
  ∏ p ∈ z.natAbs.primeFactors.filter (fun p => 2 < p), (p:ℝ)/((p:ℝ)-1)

lemma split_cost (b K : ℕ) {A : ℝ} (ha : 0 < A) (z : ℤ) :
    sing z ^ A ≤ exp (4*A * mass (small b K z)) + exp (4*A * mass (large b K z)) := by
  have h : sing z ^ A ≤ exp (2*A * mass z.natAbs.primeFactors) := by
    unfold sing
    split
    · rw [zero_rpow ha.ne']; positivity
    have pe (p : ℕ) (hp : p ∈ z.natAbs.primeFactors.filter (fun p => 2 < p)) :
        (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (BW.mono (filter_subset (fun p => 2 < p) z.natAbs.primeFactors)) (by positivity : 0 ≤ 2*A)))
    rw [mul_comm (2:ℝ) A, mul_assoc, mul_comm A,exp_mul]
    apply rpow_le_rpow _ _ ha.le
    · exact prod_nonneg fun p hp => div_nonneg (by positivity) (by linarith [pe p hp])
    unfold mass
    rw [mul_sum,exp_sum]
    apply prod_le_prod₀
    · exact fun p hp => div_nonneg (by positivity) (by linarith [pe p hp])
    intro p hp
    apply le_trans _ (add_one_le_exp _)
    have := pe p hp
    have h1 : 0 < (p:ℝ)-1 := by linarith
    have h2 : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have m : mass z.natAbs.primeFactors = mass (small b K z) + mass (large b K z) := by
    unfold mass small large
    simpa only [not_le] using
      (sum_filter_add_sum_filter_not z.natAbs.primeFactors (fun p => p ≤ max b (2*K))
        (fun p => 1/(p:ℝ))).symm
  rw [m] at h
  rcases le_total (mass (small b K z)) (mass (large b K z)) with hle|hle
  · exact h.trans ((exp_le_exp.mpr (by nlinarith : 2*A*(mass (small b K z)+mass (large b K z)) ≤
      4*A*mass (large b K z))).trans (le_add_of_nonneg_left (by positivity)))
  · exact h.trans ((exp_le_exp.mpr (by nlinarith : 2*A*(mass (small b K z)+mass (large b K z)) ≤
      4*A*mass (small b K z))).trans (le_add_of_nonneg_right (by positivity)))

end UniformPC

noncomputable section
namespace UniformPC
open BW Finset Real

def UBound (B : ℕ) (a D : ℝ) :=
  ∀ (S : Finset ℕ) (F : ℕ → Finset ℕ) (N : ℕ),
      S.card ≤ N → (∀ p ∈ S.biUnion F, Nat.Prime p) →
      (∀ k : ℕ, 1 ≤ k → (hot S F N k).card ≤ B*k^2) →
      (∑ j ∈ S, exp (a * mass (F j))) ≤ D*N

lemma bigSum {A C : ℝ} (hc : UBound 2 (4*A) C)
    {b K n : ℕ} (hb : 2 ≤ b) (hn : 1 ≤ n)
    (d u : ℤ) (S : Finset (Fin n)) (hu : 0 < u.natAbs) (hu' : u.natAbs ≤ 2*K)
    (hz : ∀ j ∈ S, (d + u * (b:ℤ)^j.val).natAbs ≤ 2*b^n) :
    (∑ j ∈ S, exp (4*A * mass (large b K (d + u * (b:ℤ)^j.val)))) ≤ C*(2*(n:ℝ)) := by
  let T := S.image Fin.val
  have ht : T ⊆ range n := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr i.isLt
  let F := fun j : ℕ => large b K (d + u*(b:ℤ)^j)
  have h0 : T.card ≤ n := by simpa using card_le_card ht
  have pf : ∀ p ∈ T.biUnion F, Nat.Prime p := by
    intro p hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp hj).1
  have h1 : ∀ j ∈ T, (d+u*(b:ℤ)^j).natAbs ≤ 2*b^n := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hz i hi
  have h := hc T F (2*n) (by omega) pf (bigHot hb hn T ht d u hu hu' F (fun _ => rfl) h1)
  unfold T at h
  rw [sum_image (Fin.val_injective.injOn)] at h
  push_cast at h
  exact h

lemma smallSum {A D : ℝ} {B : ℕ} (hd : UBound B (4*A) D)
    {b K e : ℕ}
    (ass : max b (2*K)+1 ≤ B ∨
      (b.Prime ∧ e=2 ∧ b/100 ≤ K ∧ K ≤ b/50 ∧ 301 ≤ B))
    (d : ℤ) (j : ℕ) (U : Finset ℤ) (hu : ∀ u ∈ U, u.natAbs ≤ K) :
    (∑ u ∈ U, exp (4*A * mass (small b K (d + (e:ℤ)*u*(b:ℤ)^j)))) ≤
      D*(2*(2*(K:ℝ)+1)) := by
  let F := fun t => small b K (d+(e:ℤ)*val K t*(b:ℤ)^j)
  let R := range (2*K+1)
  have pf : ∀ p ∈ R.biUnion F, Nat.Prime p := by
    intro p hp
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hp
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp ht).1
  have h := hd R F (2*(2*K+1)) (by simp [R]) pf (smallHot ass d j F fun _ => rfl)
  push_cast at h
  refine le_trans ?_ h
  have sub : U ⊆ R.image (val K) := by
    intro u h
    have := hu u h
    exact mem_image.mpr ⟨(u + (K:ℤ)).toNat,mem_range.mpr (by omega), by unfold val; omega⟩
  have inj : Set.InjOn (val K) R := by
    intro a ha c hcx eq
    unfold val at eq
    omega
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  rw [sum_image inj]

end UniformPC

noncomputable section
namespace UniformPC
open BW Finset Real

set_option maxHeartbeats 800000 in
lemma total {B : ℕ} {A C D R v : ℝ}
    (ha : 0 < A) (hc : 0 < C) (hd : 0 < D) (hr : 0 < R) (hv : 0 < v)
    (bc : UBound 2 (4*A) C) (bd : UBound B (4*A) D)
    {b K e n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ K) (he : e=1 ∨ e=2) (hn : 1 ≤ n)
    (ass : max b (2*K)+1 ≤ B ∨
      (b.Prime ∧ e=2 ∧ b/100 ≤ K ∧ K ≤ b/50 ∧ 301 ≤ B))
    (S : Finset (Fin n)) (d : ℤ) (U : Fin n → Finset ℤ)
    (hs : v*n ≤ (S.card:ℝ))
    (hu : ∀ j ∈ S, (K:ℝ) ≤ R*(U j).card ∧ ∀ u ∈ U j, u ≠ 0 ∧ u.natAbs ≤ K)
    (hz : ∀ j ∈ S, ∀ u ∈ U j, (d+(e:ℤ)*u*(b:ℤ)^j.val).natAbs ≤ 2*b^n) :
    ((S.card : ℝ)⁻¹) * ∑ j ∈ S, (((U j).card : ℝ)⁻¹) * ∑ u ∈ U j,
        sing (d + (e : ℤ) * u * (b : ℤ) ^ j.val) ^ A ≤ 6*R*(D+C)/v := by
  let z := fun (j : Fin n) (u : ℤ) => d+(e:ℤ)*u*(b:ℤ)^j.val
  let s := fun j u => exp (4*A*mass (small b K (z j u)))
  let t := fun j u => exp (4*A*mass (large b K (z j u)))
  let w := fun j u => sing (z j u)^A
  let I := Icc (-(K:ℤ)) K
  have hsub (j) (hj : j ∈ S) : U j ⊆ I := by
    intro u h
    have := ((hu j hj).2 u h).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hpos (j : Fin n) (u : ℤ) : 0 ≤ t j u := (exp_pos _).le
  have tx (u : ℤ) : ∑ j ∈ S.filter (fun j => u ∈ U j), t j u ≤ C*(2*n) := by
    by_cases h : (S.filter fun j => u ∈ U j).Nonempty
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hj',hj''⟩ := mem_filter.mp hj
      obtain ⟨nu,ku⟩ := (hu j hj').2 u hj''
      have eu : 0 < ((e:ℤ)*u).natAbs := Int.natAbs_pos.mpr
        (mul_ne_zero (by omega) nu)
      have vu : ((e:ℤ)*u).natAbs ≤ 2*K := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (by omega) ku
      exact bigSum bc hb hn d ((e:ℤ)*u) _ eu vu
        (fun i hi => hz i (mem_filter.mp hi).1 u (mem_filter.mp hi).2)
    · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]; positivity
  have ht : ∑ j ∈ S, ∑ u ∈ U j, t j u ≤ (2*(K:ℝ)+1)*(C*(2*n)) := by
    calc
      _ = ∑ u ∈ I, ∑ j ∈ S.filter (fun j => u ∈ U j), t j u := by
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        rw [← sum_filter]
        congr 1
        ext u
        simp only [mem_filter]
        exact ⟨fun h => ⟨hsub j hj h,h⟩,fun h => h.2⟩
      _ ≤ ∑ _ ∈ I, C*(2*n) := sum_le_sum fun u _ => tx u
      _ = _ := by
        have ic : I.card = 2*K+1 := by unfold I; rw [Int.card_Icc]; omega
        rw [sum_const,nsmul_eq_mul,ic]
        push_cast
        ring
  have sn : (S.card:ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
  have hsmall : ∑ j ∈ S, ∑ u ∈ U j, s j u ≤ (n:ℝ)*(D*(2*(2*K+1))) := by
    refine le_trans (sum_le_sum (s:=S) (fun j hj => smallSum bd ass d j (U j)
      (fun u h => ((hu j hj).2 u h).2))) ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right sn (by positivity)
  have hw : ∑ j ∈ S, ∑ u ∈ U j, w j u ≤ 6*(D+C)*K*n := by
    refine le_trans (sum_le_sum (s:=S) (f:=fun j => ∑ u ∈ U j, w j u)
      (g:= fun j => ∑ u ∈ U j, (s j u+t j u)) (fun j _ => sum_le_sum
        (fun u _ => split_cost b K ha (z j u)))) ?_
    simp_rw [sum_add_distrib]
    have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
    linarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (D+C)*n by positivity)]
  have kp : 0 < (K:ℝ) := by positivity
  have sp : 0 < (S.card:ℝ) := lt_of_lt_of_le (by positivity) hs
  have scaled : (K:ℝ) * (∑ j ∈ S, ((U j).card:ℝ)⁻¹ * ∑ u ∈ U j, w j u) ≤
      R * (∑ j ∈ S, ∑ u ∈ U j, w j u) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum ?_
    intro j hj
    have h := (hu j hj).1
    have up : 0 < ((U j).card:ℝ) := pos_of_mul_pos_right (kp.trans_le h) hr.le
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ up).mpr h)
    exact sum_nonneg fun u _ => (Real.rpow_nonneg (show 0 ≤ sing (z j u) by
      unfold sing; split
      · exact le_rfl
      exact prod_nonneg fun p hp => div_nonneg (by positivity)
        (by have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
            linarith)) _)
  rw [inv_mul_le_iff₀ sp]
  apply le_of_mul_le_mul_left _ kp
  refine scaled.trans ((mul_le_mul_of_nonneg_left hw hr.le).trans ?_)
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hv]
  convert mul_le_mul_of_nonneg_left hs (show 0 ≤ 6*R*(D+C)*K by positivity) using 1 <;> ring

end UniformPC

open Finset Real

theorem Conjectures.Goldbach.PcUniformShiftMoments : (by
  classical
  exact let S_sing : ℤ → ℝ := fun N =>
    if N = 0 then 0
    else ∏ p ∈ N.natAbs.primeFactors.filter (fun p => 2 < p), (p : ℝ) / ((p : ℝ) - 1)
  (∀ (b e K : ℕ) (A υ : ℝ), 100 ≤ b → (e = 1 ∨ e = 2) → 1 ≤ K → 0 < A → 0 < υ → υ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (S : Finset (Fin h)) (T₀ : ℤ) (U : Fin h → Finset ℤ),
      1 ≤ h → υ * (h : ℝ) ≤ (S.card : ℝ) →
      (∀ j ∈ S, (U j).Nonempty ∧ ∀ u ∈ U j, u ≠ 0 ∧ u.natAbs ≤ K) →
      (∀ j ∈ S, ∀ u ∈ U j, (T₀ + (e : ℤ) * u * (b : ℤ) ^ (j : ℕ)).natAbs ≤ 2 * b ^ h) →
      ((S.card : ℝ)⁻¹) * ∑ j ∈ S, (((U j).card : ℝ)⁻¹) * ∑ u ∈ U j,
        S_sing (T₀ + (e : ℤ) * u * (b : ℤ) ^ (j : ℕ)) ^ A ≤ C) ∧
  (∀ (A υ : ℝ), 0 < A → 0 < υ → υ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (b K h : ℕ) (S : Finset (Fin h)) (T₀ : ℤ) (U : Fin h → Finset ℤ),
      4001 ≤ b → Nat.Prime b → b / 100 ≤ K → K ≤ b / 50 → 1 ≤ h → υ * (h : ℝ) ≤ (S.card : ℝ) →
      (∀ j ∈ S, (K : ℝ) / 2 ≤ ((U j).card : ℝ) ∧ ∀ u ∈ U j, u ≠ 0 ∧ u.natAbs ≤ K) →
      (∀ j ∈ S, ∀ u ∈ U j, (T₀ + (2 : ℤ) * u * (b : ℤ) ^ (j : ℕ)).natAbs ≤ 2 * b ^ h) →
      ((S.card : ℝ)⁻¹) * ∑ j ∈ S, (((U j).card : ℝ)⁻¹) * ∑ u ∈ U j,
        S_sing (T₀ + (2 : ℤ) * u * (b : ℤ) ^ (j : ℕ)) ^ A ≤ C)) := by
  intro S_sing
  constructor
  · intro b e K A v hb he hk ha hv _
    obtain ⟨C,hc,bc⟩ := BW.avg 2 le_rfl (4*A) (by positivity)
    obtain ⟨D,hd,bd⟩ := BW.avg (max b (2*K)+1) (by omega) (4*A) (by positivity)
    refine ⟨6*(K:ℝ)*(D+C)/v,by positivity,?_⟩
    intro n S d U hn hs hu hz
    refine UniformPC.total ha hc hd (by positivity : 0 < (K:ℝ)) hv bc bd
      (by omega : 2 ≤ b) hk he hn (Or.inl le_rfl) S d U hs ?_ hz
    intro j hj
    have h1 : (1:ℝ) ≤ (U j).card := by exact_mod_cast (hu j hj).1.card_pos
    exact ⟨le_mul_of_one_le_right (by positivity) h1,(hu j hj).2⟩
  · intro A v ha hv _
    obtain ⟨C,hc,bc⟩ := BW.avg 2 le_rfl (4*A) (by positivity)
    obtain ⟨D,hd,bd⟩ := BW.avg 301 (by decide) (4*A) (by positivity)
    refine ⟨6*2*(D+C)/v,by positivity,?_⟩
    intro b K n S d U hb pb hlo hhi hn hs hu hz
    refine UniformPC.total ha hc hd (by norm_num : (0:ℝ)<2) hv bc bd
      (by omega : 2 ≤ b) (by omega : 1 ≤ K) (Or.inr (rfl : 2 = 2)) hn
      (Or.inr ⟨pb,rfl,hlo,hhi,le_rfl⟩) S d U hs ?_ hz
    intro j hj
    exact ⟨by linarith [(hu j hj).1],(hu j hj).2⟩
end
end
end
end
end SphMS
