import Conjectures.Goldbach.KcTargetThm113Powers.TypeIBrun
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIProgressions

namespace GoldbachPreparation.TypeIRows
open Finset Filter TypeIBrun TypeIProgressions
open scoped Classical
noncomputable section

def primeWeight (q : ℕ) : ℝ := if q.Prime then 1 else 0
private theorem mod_as_remainder (a b : ℕ) : Nat.mod a b = a % b := rfl

def residueWeight (m c q : ℕ) : ℝ := if q.Prime ∧ (Nat.mod q m)=c then 1 else 0

def variation (w : ℕ → ℝ) (X : ℕ) : ℝ :=
  |w (X+1)| + |w 1| + ∑ i ∈ range X, |w (i+1)-w (i+2)|

lemma ap_succ (m c i : ℕ) :
    (ChenCore.primeAPCount ((i+1:ℕ):ℝ) m c : ℝ) - (ChenCore.primeAPCount (i:ℝ) m c : ℝ) =
      residueWeight m c (i+1) := by
  simp only [ChenCore.primeAPCount,Nat.floor_natCast]
  have seteq : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by ext j; simp; omega
  have hn : i+1 ∉ Icc 1 i := by simp
  rw [seteq,Finset.filter_insert]
  let S := (Icc 1 i).filter (fun p : ℕ => p.Prime ∧ (Nat.mod p m)=c)
  change ((if (i+1).Prime ∧ (i+1) % m=c then insert (i+1) S else S).card : ℝ)
    - (S.card:ℝ) = (if (i+1).Prime ∧ (i+1) % m=c then 1 else 0)
  have outside : i+1 ∉ S := fun h => hn (Finset.mem_filter.mp h).1
  split <;> simp [outside]

lemma discrepancy_succ (m c i : ℕ) :
    discrepancy ((i+1:ℕ):ℝ) m c - discrepancy (i:ℝ) m c =
      residueWeight m c (i+1) - kernel m * primeWeight (i+1) := by
  have ap := ap_succ m c i
  have pi := ap_succ 1 0 i
  simp only [residueWeight,mod_as_remainder,Nat.mod_one,and_true] at pi
  unfold discrepancy piCount kernel primeWeight
  rw [← ap,← pi]; ring

/-- One reduced prime progression tested against arbitrary bounded variation.
The variation is that of the weight alone, independently of m and c. -/
theorem weighted_row {N a X m : ℕ} {Y : ℝ} (hX : (X:ℝ) ≤ Y)
    (hm : 0 < m) (hca : m.Coprime a) (hcn : m.Coprime N) (hax : a*X ≤ N)
    (w : ℕ → ℝ) :
    |∑ i ∈ range X, w (i+1)*primeWeight (i+1)*
      (hit (N-a*(i+1)) m - kernel m)| ≤ variation w X * envelope Y m := by
  obtain ⟨c,hc,hcp,hclass⟩ := exists_reduced_class hm hca.symm hcn.symm
  let D (i : ℕ) := discrepancy (i:ℝ) m c
  have hD (i) (hi : i ≤ X) : |D i| ≤ envelope Y m := abs_discrepancy_le
    (Nat.cast_nonneg _) ((show (i:ℝ) ≤ X by exact_mod_cast hi).trans hX) hc hcp
  have id : (∑ i ∈ range X, w (i+1)*primeWeight (i+1)*(hit (N-a*(i+1)) m - kernel m)) =
    ∑ i ∈ range X, w (i+1)*(D (i+1) - D i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hd := hclass (i+1) ((Nat.mul_le_mul_left a (Finset.mem_range.mp hi)).trans hax)
    dsimp only [D]
    rw [discrepancy_succ]
    simp only [hit,hd,residueWeight,mod_as_remainder,primeWeight]
    by_cases pp : (i+1).Prime <;> by_cases rc : (i+1) % m=c <;> simp [pp,rc]
  rw [id,abel_identity (fun i => w (i+1)) D X]
  apply (abs_add_le ..).trans
  have endpoints : |w (X+1)*D X - w 1 * D 0| ≤ (|w (X+1)|+|w 1|)*envelope Y m := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul,add_mul]
    gcongr
    · exact hD X le_rfl
    · exact hD 0 (Nat.zero_le _)
  have diffs : |∑ i ∈ range X, (w (i+1)-w (i+2))*D (i+1)| ≤
      (∑ i ∈ range X, |w (i+1)-w (i+2)|)*envelope Y m := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD _ (mem_range.mp hi)) (abs_nonneg _)
  exact (add_le_add endpoints diffs).trans_eq (by unfold variation; ring)

def sieveDivisors (P : Finset ℕ) (R : ℕ) :=
  (P.powerset.filter (fun s => s.card ≤ R)).image divisor

lemma flatten {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (f : ℕ → ℝ) (R : ℕ) :
    trunc P f R = ∑ e ∈ sieveDivisors P R, (ArithmeticFunction.moebius e : ℝ) * f e := by
  let S := P.powerset.filter (fun s => s.card ≤ R)
  have part : S = (range (R+1)).biUnion (fun j => P.powersetCard j) := by
    ext s
    simp only [S,Finset.mem_filter,Finset.mem_powerset,Finset.mem_biUnion,Finset.mem_range,Finset.mem_powersetCard]
    constructor
    · rintro ⟨hs,hr⟩; exact ⟨s.card,by omega,hs,rfl⟩
    · rintro ⟨j,hj,hs,hc⟩; exact ⟨hs,by omega⟩
  have inj : Set.InjOn divisor S := by
    intro s hs t ht eq
    have h1 := (arithmetic (fun p hp => hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp))).2.1
    have h2 := (arithmetic (fun p hp => hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1) hp))).2.1
    exact h1.symm.trans ((congrArg Nat.primeFactors eq).trans h2)
  change _ = ∑ e ∈ S.image divisor, _
  rw [Finset.sum_image inj,part,Finset.sum_biUnion]
  · rfl
  · intro i _ j _ hn; apply Finset.disjoint_left.mpr
    intro s hi hj
    exact hn ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)

lemma split_divisor {N a Z R h e : ℕ} (he : e ∈ sieveDivisors (primes N a Z) R)
    (hr : Rough Z h) (hca : h.Coprime a) (hcn : h.Coprime N) :
    0 < e ∧ (∀ p ∈ e.primeFactors, p ≤ Z) ∧ (h*e).Coprime a ∧ (h*e).Coprime N ∧ h.Coprime e := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hd := divisor_support hsub hr hca hcn
  refine ⟨hd.1,?_,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2.1⟩
  rw [hd.2.1]
  exact fun p hp => (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp (Finset.mem_filter.mp (hsub hp)).1).2

lemma hit_mul {h e : ℕ} (hc : h.Coprime e) (v : ℕ) :
    hit v h * hit v e = hit v (h*e) := by
  unfold hit
  have hi : h*e ∣ v ↔ h ∣ v ∧ e ∣ v :=
    ⟨fun hd => ⟨(dvd_mul_right ..).trans hd,(dvd_mul_left ..).trans hd⟩,
      fun hd => hc.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
  simp only [hi]; by_cases hh : h ∣ v <;> by_cases he : e ∣ v <;> simp [hh,he]

def testSum (X : ℕ) (w : ℕ → ℝ) := ∑ i ∈ range X, w (i+1)*primeWeight (i+1)

lemma retained_difference {N a Z X R h : ℕ} (w : ℕ → ℝ) (hr : Rough Z h)
    (ha : h.Coprime a) (hn : h.Coprime N) :
    let P := primes N a Z
    (∑ i ∈ range X, w (i+1)*primeWeight (i+1)*hit (N-a*(i+1)) h * trunc P (hit (N-a*(i+1))) R) -
      kernel h * trunc P kernel R * testSum X w =
    ∑ e ∈ sieveDivisors P R, (ArithmeticFunction.moebius e:ℝ) *
      ∑ i ∈ range X, w (i+1)*primeWeight (i+1)*(hit (N-a*(i+1)) (h*e) - kernel (h*e)) := by
  intro P
  have pp (p) (hp : p ∈ P) := (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp (Finset.mem_filter.mp hp).1).1
  simp_rw [flatten pp]
  rw [Finset.mul_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hc := (split_divisor he hr ha hn).2.2.2.2
  unfold testSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hit_mul hc]
  unfold kernel
  rw [Nat.totient_mul hc,Nat.cast_mul]
  ring

theorem retained_BV {N a X Z R K : ℕ} {Y W : ℝ} (U : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hX : (X:ℝ) ≤ Y) (hax : a*X ≤ N) (hW : 0 ≤ W)
    (hh : ∀ h ∈ U, 0 < h ∧ Rough Z h ∧ h.Coprime a ∧ h.Coprime N ∧ variation (w h) X ≤ W)
    (hK : ∀ h ∈ U, ∀ e ∈ sieveDivisors (primes N a Z) R, h*e ≤ K) :
    let P := primes N a Z
    |(∑ h ∈ U, ∑ i ∈ range X, w h (i+1)*primeWeight (i+1)*hit (N-a*(i+1)) h *
       trunc P (hit (N-a*(i+1))) R) - (∑ h ∈ U, kernel h * trunc P kernel R * testSum X (w h))| ≤
      W * ∑ q ∈ Icc 1 K, envelope Y q := by
  intro P
  let E := sieveDivisors P R
  let T := U ×ˢ E
  let m (u : ℕ × ℕ) := u.1*u.2
  have info (u) (hu : u ∈ T) := Finset.mem_product.mp hu
  have divs (u) (hu : u ∈ T) := split_divisor (info u hu).2 (hh _ (info u hu).1).2.1
    (hh _ (info u hu).1).2.2.1 (hh _ (info u hu).1).2.2.2.1
  have hp (u) (hu : u ∈ T) : 0 < u.1 ∧ 0 < u.2 := ⟨(hh _ (info u hu).1).1,(divs u hu).1⟩
  have inj := rough_smooth_injective T (Z:ℝ) hp
    (fun u hu p hpr => by
      apply Nat.cast_lt.mpr <| lt_of_not_ge ?_
      intro hz
      exact (hh _ (info u hu).1).2.1 p (Nat.prime_of_mem_primeFactors hpr) hz (Nat.dvd_of_mem_primeFactors hpr))
    (fun u hu p hpr => by exact_mod_cast (divs u hu).2.1 p hpr)
  have sub : T.image m ⊆ Icc 1 K := by
    intro k hk; obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hp u hu).1 (hp u hu).2,hK _ (info u hu).1 _ (info u hu).2⟩
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ h ∈ U, ∑ e ∈ E, W*envelope Y (h*e) := by
          apply Finset.sum_le_sum
          intro h hm
          obtain ⟨hpos,hr,hca,hcn,hv⟩ := hh h hm
          rw [retained_difference (w h) hr hca hcn]
          apply (Finset.abs_sum_le_sum_abs ..).trans
          apply Finset.sum_le_sum
          intro e he
          have hd := split_divisor he hr hca hcn
          rw [abs_mul]
          have hμ : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=e)
          calc _ ≤ 1*(W*envelope Y (h*e)) := mul_le_mul hμ
                 ((weighted_row hX (Nat.mul_pos hpos hd.1) hd.2.2.1 hd.2.2.2.1 hax _).trans
                   (mul_le_mul_of_nonneg_right hv (envelope_nonneg ..))) (abs_nonneg _) zero_le_one
               _ = _ := one_mul _
       _ = W * ∑ q ∈ T.image m, envelope Y q := by
          rw [Finset.sum_image inj,Finset.mul_sum,Finset.sum_product]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
          (fun q _ _ => envelope_nonneg Y q)) hW

def raw (N a Z X : ℕ) (U : Finset ℕ) (w : ℕ → ℕ → ℝ) :=
  ∑ h ∈ U, ∑ i ∈ range X, w h (i+1)*primeWeight (i+1)*hit (N-a*(i+1)) h *
    avoid (primes N a Z) (N-a*(i+1))

lemma shift_sum (X : ℕ) (f : ℕ → ℝ) : ∑ q ∈ Icc 1 X, f q = ∑ i ∈ range X, f (i+1) := by
  induction X with
  | zero => simp
  | succ i ih =>
    have eq : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by ext q; simp; omega
    rw [eq,Finset.sum_insert (by simp),Finset.sum_range_succ,ih,add_comm]

lemma lift_brun {N a Z X R : ℕ} (U : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    let P := primes N a Z
    let Q := fun h : ℕ => (Icc 1 X).filter (fun q => q.Prime ∧ h ∣ N-a*q)
    |raw N a Z X U w - ∑ h ∈ U, ∑ i ∈ range X,
      w h (i+1)*primeWeight (i+1)*hit (N-a*(i+1)) h*trunc P (hit (N-a*(i+1))) R| ≤
    ∑ h ∈ U, |∑ q ∈ Q h, w h q * (trunc P (hit (N-a*q)) R - avoid P (N-a*q))| := by
  intro P Q
  unfold raw
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_of_eq <| Finset.sum_congr rfl ?_
  intro h _
  rw [← Finset.sum_sub_distrib,← abs_neg,← Finset.sum_neg_distrib]
  congr 1
  simp only [Q,Finset.sum_filter,shift_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold hit primeWeight
  by_cases pp : (i+1).Prime <;> by_cases hd : h ∣ N-a*(i+1) <;> simp [pp,hd]
  ring

lemma test_le {X : ℕ} (w : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D) (hw : ∀ q ∈ Icc 1 X, |w q| ≤ D) :
    |testSum X w| ≤ X*D := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ _i ∈ range X, D := by
          apply Finset.sum_le_sum
          intro i hi; unfold primeWeight; split
          · simpa using hw (i+1) (Finset.mem_Icc.mpr ⟨by omega,Finset.mem_range.mp hi⟩)
          · simpa using hd
       _ = _ := by simp

/-- Complete Type I prime progression comparison, including Brun remainder,
the signed BV error and replacing the truncated local factor by its actual
Euler product. Only amplitude and total variation conditions on w remain. -/
theorem effective_rows (ζ A : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌊Real.exp (L^ζ)⌋₊
      ∀ (a : ℕ) (U : Finset ℕ) (w : ℕ → ℕ → ℝ), 1 ≤ a → (a:ℝ) ≤ (N:ℝ)^(1/100:ℝ) →
      U ⊆ Icc 1 ⌊(N:ℝ)^(23/50:ℝ)⌋₊ →
      (∀ h ∈ U, Rough Z h ∧ h.Coprime a ∧ h.Coprime N ∧ variation (w h) (N/a) ≤ 8*L^2) →
      (∀ h ∈ U, ∀ q ∈ Icc 1 (N/a), |w h q| ≤ L^2) →
      |raw N a Z (N/a) U w - (∏ p ∈ primes N a Z, (1-density p)) *
        (∑ h ∈ U, kernel h * testSum (N/a) (w h))| ≤ C*((N:ℝ)/a)*L^(-A) := by
  obtain ⟨C,hC,brun⟩ := effective_rough_replacement A ζ hA hζ hζ1
  obtain ⟨K,hK,bv⟩ := eventually_mean_of_multiplier (A+2) (by linarith)
  refine ⟨3+8*K+2*Real.exp 1,by positivity,?_⟩
  have tL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [brun,tendsto_natCast_atTop_atTop.eventually bv,tL.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N hb hBV hl hN
  dsimp only
  intro a U w ha haN hu hh hw
  let L := Real.log (N:ℝ)
  let Z := ⌊Real.exp (L^ζ)⌋₊
  let R := depth C L
  let H := ⌊(N:ℝ)^(23/50:ℝ)⌋₊
  let X := N/a
  let Y := (N:ℝ)/a
  let P := primes N a Z
  let Q := fun h : ℕ => (Icc 1 X).filter (fun q => q.Prime ∧ h ∣ N-a*q)
  have lp : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have np : 0 < (N:ℝ) := by linarith
  have yp : 0 ≤ Y := by dsimp [Y]; positivity
  have xa : a*X ≤ N := Nat.mul_div_le ..
  have hqs h (hm : h ∈ U) q (hq : q ∈ Q h) :=
    Finset.mem_filter.mp hq
  have hBS := hb a U Q w ha haN hu (fun h hm => ⟨(hh h hm).1,(hh h hm).2.1,(hh h hm).2.2.1⟩)
    (fun h hm q hq => ⟨(Nat.mul_le_mul_left a (Finset.mem_Icc.mp (hqs h hm q hq).1).2).trans xa,
      (hqs h hm q hq).2.2,hw h hm q (hqs h hm q hq).1⟩)
  let F := ∏ p ∈ P, (1-density p)
  let orig := raw N a Z X U w
  let main := ∑ h ∈ U, kernel h * testSum X (w h)
  let retained := ∑ h ∈ U, ∑ i ∈ range X, w h (i+1)*primeWeight (i+1)*
    hit (N-a*(i+1)) h * trunc P (hit (N-a*(i+1))) R
  have rough : |orig-retained| ≤ 3*Y*L^(-A) := (lift_brun U w).trans hBS.1
  have hcut h (hm : h ∈ U) e (he : e ∈ sieveDivisors P R) : h*e ≤ ⌊(N:ℝ)^(12/25:ℝ)⌋₊ := by
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
    have eBound := hBS.2.2 s (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1)
      ((Finset.mem_filter.mp hs).2.trans (Nat.le_succ _))
    have hBound := (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp (hu hm)).2
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc _ ≤ (N:ℝ)^(23/50:ℝ)*(N:ℝ)^(1/50:ℝ) := mul_le_mul hBound eBound (by positivity) (by positivity)
         _ = _ := by rw [← Real.rpow_add np]; norm_num
  have hpow2 : L^2*L^(-(A+2)) = L^(-A) := by rw [← Real.rpow_two,← Real.rpow_add lp]; congr 1; ring
  have analytic : |retained-trunc P kernel R*main| ≤ 8*K*Y*L^(-A) := by
    have rawBV := retained_BV (X := X) (Y := Y) U w Nat.cast_div_le xa (by positivity : 0 ≤ 8*L^2)
      (fun h hm => ⟨(Finset.mem_Icc.mp (hu hm)).1,hh h hm⟩) hcut
    have eq : (∑ h ∈ U, kernel h * trunc P kernel R * testSum X (w h)) = trunc P kernel R*main := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    change |retained - (∑ h ∈ U, kernel h * trunc P kernel R * testSum X (w h))| ≤ _ at rawBV
    rw [eq] at rawBV
    apply rawBV.trans
    calc _ ≤ (8*L^2)*(K*Y*L^(-(A+2))) := mul_le_mul_of_nonneg_left
                (hBV a (by exact_mod_cast ha) haN) (by positivity)
         _ = _ := by rw [← hpow2]; ring
  have hmabs : |main| ≤ 2*Real.exp 1*(Y*L^3) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ h ∈ U, kernel h*(Y*L^2) := by
            apply Finset.sum_le_sum
            intro h hm
            rw [abs_mul, abs_of_nonneg (show 0 ≤ kernel h by unfold kernel; positivity)]
            apply mul_le_mul_of_nonneg_left _ (by unfold kernel; positivity)
            exact (test_le _ _ (sq_nonneg _) (hw h hm)).trans
              (mul_le_mul_of_nonneg_right (Nat.cast_div_le : (X:ℝ) ≤ Y) (sq_nonneg _))
         _ ≤ _ := by
           rw [← Finset.sum_mul]
           have hHN : H ≤ N := by
             exact_mod_cast (Nat.floor_le (by positivity) :
               (H:ℝ) ≤ (N:ℝ)^(23/50:ℝ)).trans (Real.rpow_le_self_of_one_le n1 (by norm_num))
           have bound := (Finset.sum_le_sum_of_subset_of_nonneg (hu.trans (Finset.Icc_subset_Icc_right hHN))
                   (fun q _ _ => by positivity : ∀ q ∈ Icc 1 N, q ∉ U → 0 ≤ 1/(q.totient:ℝ))).trans
               (ExceptionalModuli.sum_inv_totient_le N (by omega))
           have help : 1+L ≤ 2*L := by linarith [show 1 ≤ L from hl]
           calc _ ≤ (Real.exp 1*(2*L))*(Y*L^2) := mul_le_mul_of_nonneg_right
                      (bound.trans (mul_le_mul_of_nonneg_left help (Real.exp_pos _).le)) (by positivity)
                _ = _ := by ring
  have factor : |trunc P kernel R * main - F * main| ≤ 2*Real.exp 1*Y*L^(-A) := by
    rw [← sub_mul,abs_mul]
    apply (mul_le_mul hBS.2.1 hmabs (abs_nonneg _) (Real.rpow_nonneg lp.le _)).trans_eq
    have p3 : L^3*L^(-(A+3)) = L^(-A) := by rw [← Real.rpow_natCast,← Real.rpow_add lp]; congr 1; norm_num
    rw [← p3]; ring
  change |orig-F*main| ≤ _
  apply (abs_sub_le orig retained (F*main)).trans
  apply (add_le_add rough (abs_sub_le retained (trunc P kernel R*main) (F*main))).trans
  linarith [analytic,factor]

end
end GoldbachPreparation.TypeIRows
