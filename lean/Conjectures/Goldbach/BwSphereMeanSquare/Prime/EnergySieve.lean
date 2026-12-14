import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Base
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.SieveFoundation

-- Interval version of Conjectures.Goldbach.DynShiftSieve, using its Selberg weights.
namespace SpBWA.EnergySieve
open SpBWA.SieveFoundation
open OAI.Problem337 Finset Filter CentralSelberg
noncomputable section
def shiftSieve (d U T P : ℕ) (he : 2 ∣ d) (hP : Squarefree P) : BoundingSieve :=
  PrimePairSieve.imageSieve (Ico (U+d) (U+d+T)) (fun t => t*(t-d)) P hP
    (goldbachSieveDensity d) (goldbachSieveDensity_isMultiplicative d)
    (fun p hp _ => goldbachSieveDensity_prime_pos d p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one d p hp (fun _ => he))

theorem remainder (d U T P j : ℕ) (he : 2 ∣ d) (hP : Squarefree P) [NeZero j] :
    |(shiftSieve d U T P he hP).rem j| ≤ goldbachSieveRootCount d j := by
  classical
  have hf : (Ico (U+d) (U+d+T)).filter (fun t => j ∣ t*(t-d)) =
      (Ico (U+d) (U+d+T)).filter (fun t : ℕ => (t : ZMod j)*((d : ZMod j)-t) = 0) := by
    apply filter_congr
    intro t ht
    have hd : d ≤ t := by have := (mem_Ico.mp ht).1; omega
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sub hd]
    constructor <;> intro h <;> linear_combination -h
  unfold shiftSieve
  rw [PrimePairSieve.imageSieve_rem, hf, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h := zmod_predicate_Ico_discrepancy j (fun x : ZMod j => x*((d : ZMod j)-x) = 0) (U+d) T
  rw [← goldbachSieveRootCount_eq_filter_card] at h
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using h

theorem sifted_bound (d U T P z : ℕ) (he : 2 ∣ d) (hP : Squarefree P) (hz : 1 ≤ z) :
    (((Ico (U+d) (U+d+T)).filter (fun t => P.Coprime (t*(t-d)))).card : ℝ) ≤
      (T:ℝ) / GoldbachSelberg.denominator d P z + (z:ℝ)^2*(1+Real.log z)^4 := by
  let s := shiftSieve d U T P he hP
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator d P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply sum_congr rfl
    intro l hl
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro a ha b hb
    change a ∈ P.divisors at ha
    change b ∈ P.divisors at hb
    let : NeZero a := ⟨(Nat.pos_of_mem_divisors ha).ne'⟩
    let : NeZero b := ⟨(Nat.pos_of_mem_divisors hb).ne'⟩
    let : NeZero (a.lcm b) := ⟨Nat.lcm_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    have ha' := goldbachSieveRootCount_le_two_pow d a (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha))
    have hb' := goldbachSieveRootCount_le_two_pow d b (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb))
    calc
      _ ≤ (goldbachSieveRootCount d (a.lcm b) : ℝ) := remainder d U T P _ he hP
      _ ≤ _ := by exact_mod_cast (goldbachSieveRootCount_lcm_le d a b).trans (Nat.mul_le_mul ha' hb'))
  rw [hnorm] at h
  have hs : s.siftedSum = _ := PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [hs] at h
  have hm : s.totalMass = T := by change ((Ico (U+d) (U+d+T)).card : ℝ) = T; simp
  rwa [hm] at h

def pairs (d U T : ℕ) := (Ico U (U+T)).filter fun n => n.Prime ∧ (n+d).Prime

theorem count (d U T y : ℕ) (hy : 2 ≤ y)
    (hne : (pairs d U T).filter (fun n => ¬ n ≤ y) ≠ ∅) :
    2 ∣ d ∧ ((pairs d U T).card : ℝ) ≤
    (((Ico (U+d) (U+d+T)).filter
      (fun t => (primorial y).Coprime (t*(t-d)))).card : ℝ) + y := by
  obtain ⟨n,hn⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨hnA,hny⟩ := mem_filter.mp hn
  obtain ⟨_,hp,hq⟩ := mem_filter.mp hnA
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨⟨j-i, by omega⟩, ?_⟩
  let A := pairs d U T
  let F := (Ico (U+d) (U+d+T)).filter (fun t => (primorial y).Coprime (t*(t-d)))
  have hsmall : (A.filter (fun n => n ≤ y)).card ≤ y := by
    suffices A.filter (fun n => n ≤ y) ⊆ Icc 1 y from by simpa using card_le_card this
    intro n hn
    obtain ⟨hnA,hny⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨(mem_filter.mp hnA).2.1.one_le,hny⟩
  have hlarge : (A.filter (fun n => ¬ n ≤ y)).card ≤ F.card := by
    apply Finset.card_le_card_of_injOn (fun n => n+d)
    · intro n hn
      obtain ⟨hnA,hny⟩ := mem_filter.mp hn
      obtain ⟨hI,h1,h2⟩ := mem_filter.mp hnA
      obtain ⟨_,_⟩ := mem_Ico.mp hI
      change n+d ∈ (Ico (U+d) (U+d+T)).filter _
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [Nat.add_sub_cancel]
      exact (h2.coprime_iff_not_dvd.mpr (fun hd => by have := h2.dvd_primorial_iff.mp hd; omega)).symm.mul_right
        (h1.coprime_iff_not_dvd.mpr (fun hd => hny (h1.dvd_primorial_iff.mp hd))).symm
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have hsplit := Finset.card_filter_add_card_filter_not (fun n : ℕ => n ≤ y) (s := A)
  change (A.card : ℝ) ≤ F.card + y
  exact_mod_cast (show A.card ≤ F.card + y by omega)

theorem zeromass (y : ℕ) : Real.log ((y:ℝ)+1) ≤ mass 0 y := by
  apply (harmonic_product y).trans_eq
  apply prod_congr rfl
  intro p hp
  have h := Nat.prime_of_mem_primesLE hp
  have hp1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
  rw [wgt, rho, goldbachSieveDensity_prime _ _ h, ite_eq_left (dvd_zero p), one_div]
  have hne : 0 < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  field_simp
  ring

theorem bound :
    ∃ N : ℕ, 16 ≤ N ∧ ∀ T : ℕ, N ≤ T → ∀ U d : ℕ,
      ((pairs d U T).card : ℝ) * Real.log T ^ 2 ≤
        5000 * T * (if d = 0 then Real.log T else singular d) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max N 16, le_max_right .., ?_⟩
  intro T hT U d
  obtain ⟨hn,ht⟩ := max_le_iff.mp hT
  obtain ⟨y,hy,hlog,herr⟩ := hN T hn
  have hl : 1 ≤ Real.log T := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
      (show (2:ℝ)^4 ≤ (T:ℝ) by exact_mod_cast (show 2^4 ≤ T from ht))
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  let v := if d = 0 then Real.log T else singular d
  have hv : 1 ≤ v := by unfold v; split <;> first | exact hl | exact singular_one_le d
  have hvT := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) T)
  have hyL := mul_nonneg (Nat.cast_nonneg (α:=ℝ) y) (sq_nonneg (Real.log T))
  by_cases hne : (pairs d U T).filter (fun n => ¬ n ≤ y) = ∅
  · have hsub : pairs d U T ⊆ Icc 1 y := by
      intro n hn
      refine mem_Icc.mpr ⟨(mem_filter.mp hn).2.1.one_le,?_⟩
      by_contra h
      exact notMem_empty n (hne ▸ (mem_filter.mpr ⟨hn,h⟩ : n ∈ (pairs d U T).filter (fun n => ¬ n ≤ y)))
    have hb : ((pairs d U T).card : ℝ) ≤ y := by exact_mod_cast (show (pairs d U T).card ≤ y by simpa using card_le_card hsub)
    have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg (Real.log T))
    have h0 := mul_nonneg (mul_nonneg (sq_nonneg ((y^8:ℕ):ℝ)) (show (0:ℝ) ≤ (1+Real.log (y^8:ℕ))^4 by positivity)) (sq_nonneg (Real.log T))
    change _ ≤ 5000 * T * v
    nlinarith only [hm,hyL,herr,hvT,h0,Nat.cast_nonneg (α:=ℝ) T]
  obtain ⟨he,hcount⟩ := count d U T y hy hne
  let D := GoldbachSelberg.denominator d (primorial y) (y^8)
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < D := GoldbachSelberg.denominator_pos d _ he (squarefree_primorial _) hz
  have hcut := retained d y he hy
  change mass d y ≤ 2*D at hcut
  have hDen : (Real.log T)^2 ≤ 4096 * v * D := by
    by_cases hd : d = 0
    · rw [show v = Real.log T by simp [v,hd]]
      rw [hd] at hcut
      have h : Real.log T ≤ 4096 * D := by linarith [zeromass y]
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ Real.log T by linarith)]
    · rw [show v = singular d by simp [v,hd]]
      have hsq := pow_le_pow_left₀ (show 0 ≤ Real.log T by linarith) hlog 2
      have hEu := euler_mass d y he (Nat.pos_of_ne_zero hd)
      change _ ≤ 2*singular d * mass d y at hEu
      nlinarith only [hsq,hEu,mul_le_mul_of_nonneg_left hcut (a := singular d) (by linarith [singular_one_le d])]
  have hmain : ((T:ℝ)/D)*(Real.log T)^2 ≤ 4096*(T:ℝ)*v := by
    calc
      _ ≤ ((T:ℝ)/D)*(4096*v*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp <;> ring
  have hs := sifted_bound d U T (primorial y) (y^8) he (squarefree_primorial _) hz
  have hK := hcount.trans (add_le_add_left hs (y:ℝ))
  have hK' := mul_le_mul_of_nonneg_right hK (sq_nonneg (Real.log T))
  change _ ≤ 5000 * T * v
  dsimp [D] at hmain
  nlinarith only [hmain,hK',herr,hvT,hyL,Nat.cast_nonneg (α:=ℝ) T]

end
end SpBWA.EnergySieve
