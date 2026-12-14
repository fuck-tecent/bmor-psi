import Conjectures.Goldbach.Anon01Shift.Sieve
import Conjectures.Goldbach.Anon06Mobius.Mean

/- The exceptional smooth factors inherit a covering by unions of missed pools.
A weighted second moment on this covering gives a saving for the first moment as well. -/



noncomputable section
open Finset Filter DeltaMean DeltaTransfer
open scoped Classical
namespace DeltaShift

lemma w_eq (n : ℕ) : w n = a n ^ 2 / n := rfl

lemma covered {S : Finset ℕ} {H : ℕ} {J : Finset (Finset ℕ)}
    {P : Finset ℕ → Finset ℕ} (hc : ∀ n ∈ S, ∃ j ∈ J, n ∈ sift H (P j)) :
    ∑ n ∈ S, w n ≤ ∑ j ∈ J, mass H (P j) := by
  let f (n : ℕ) (j : Finset ℕ) := if n ∈ sift H (P j) then w n else 0
  have hf (n : ℕ) (j : Finset ℕ) : 0 ≤ f n j := by
    unfold f
    split
    · exact wpos n
    · exact le_rfl
  calc
    _ ≤ ∑ n ∈ S, ∑ j ∈ J, f n j := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨j,hj,hp⟩ := hc n hn
      exact (show w n = f n j from (ite_eq_left hp).symm).le.trans
        (single_le_sum (fun j _ => hf n j) hj)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      unfold f
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun n hn => (mem_filter.mp hn).2) (fun n _ _ => wpos n)

lemma single_mass (hd : PrimeBound) {A B η : ℝ} (_hB : 0 < B)
    {H : ℕ} (hl : 1 ≤ Real.log H)
    (ha : psum (small H) ≤ (1/2:ℝ) * Real.log (Real.log H) + A)
    (hb : mass H (small H) ≤ B * (Real.log H)^(1/2:ℝ))
    {P : Finset ℕ} (hP : P ⊆ small H)
    (hmass : (1/2 - 3*η/8) * Real.log (Real.log H) ≤ psum P) :
    mass H P ≤ Real.exp (8*total*A) * B * Real.log H ^ (1/2+3*total*η) := by
  have h0 := total_nn
  have hl0 : 0 < Real.log H := by linarith
  have ht := put_all hd H P (small H \ P)
    (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).2)
  rw [sdiff_union_of_subset hP, sum_sdiff_eq_sub hP] at ht
  have hi : psum (small H) - psum P ≤ A + 3*η/8*Real.log (Real.log H) := by
    linarith
  have he : 8*total*(psum (small H) - psum P) ≤
      8*total*A + Real.log (Real.log H)*(3*total*η) :=
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*total)).trans_eq (by ring)
  refine ht.trans ((mul_le_mul (Real.exp_le_exp.mpr he) hb
    (sum_nonneg fun n _ => wpos n) (Real.exp_pos _).le).trans_eq ?_)
  rw [Real.exp_add,← Real.rpow_def_of_pos hl0,Real.rpow_add hl0]
  ring

def family (η : ℝ) (H : ℕ) (S : Finset ℕ) : Prop :=
  ∃ J : Finset (Finset ℕ), ∃ P : Finset ℕ → Finset ℕ,
    (J.card:ℝ) ≤ Real.log H ^ (η/8) ∧
    (∀ j ∈ J, P j ⊆ small H ∧ (1/2-3*η/8)*Real.log (Real.log H) ≤ psum (P j)) ∧
    (∀ n ∈ S, ∃ j ∈ J, n ∈ sift H (P j))

lemma family_mass (hd : PrimeBound) (hm : MertensUpper) {η : ℝ}
    (he : η/8+3*total*η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, family η H S →
      ∑ n ∈ S, w n ≤ C * Real.log H ^ (51/100:ℝ) := by
  obtain ⟨A,ha⟩ := hm
  obtain ⟨B,hB,hb⟩ := rough DeltaHeight.lower
  let C := Real.exp (8*total*A)*B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  filter_upwards [ha,hb,log_atTop.eventually_ge_atTop 1] with H h1 h2 hl S hf
  obtain ⟨J,P,hcard,hP,hcover⟩ := hf
  have hl0 : 0 < Real.log H := by linarith
  have hs (j : Finset ℕ) (hj : j ∈ J) :=
    single_mass hd hB hl h1 h2 (hP j hj).1 (hP j hj).2
  refine (covered hcover).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.rpow_add hl0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by linarith)) hc.le

lemma mass_cauchy (S : Finset ℕ) :
    (∑ d ∈ S, |a d|/d)^2 ≤ (∑ d ∈ S, w d) * ∑ d ∈ S, (1:ℝ)/d := by
  let v := fun d : ℕ => Real.sqrt (1/(d:ℝ))
  have ht (d : ℕ) : v d ^ 2 = 1/(d:ℝ) := Real.sq_sqrt (by positivity)
  have hu (d : ℕ) : |a d|/d = (|a d| * v d)*v d := by rw [mul_assoc,← sq,ht,mul_one_div]
  have hw (d : ℕ) : (|a d| * v d)^2 = w d := by rw [mul_pow,sq_abs,ht,mul_one_div,w_eq]
  simp_rw [hu]
  have hs := sum_mul_sq_le_sq_mul_sq S (fun d => |a d| * v d) v
  simp_rw [hw,ht] at hs
  exact hs

lemma family_abs (hd : PrimeBound) (hm : MertensUpper) {η : ℝ}
    (he : η/8+3*total*η ≤ 1/100) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 H → family η H S →
      ∑ d ∈ S, |a d|/d ≤ C * Real.log H ^ (151/200:ℝ) := by
  obtain ⟨C,hC,hmass⟩ := family_mass hd hm he
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hmass,log_atTop.eventually_ge_atTop 1] with H hmass hl S hs hf
  have hl0 : 0 < Real.log H := by linarith
  have hv := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (harmonic_top hl)
  apply le_of_sq_le_sq _ (by positivity)
  refine (mass_cauchy S).trans ((mul_le_mul (hmass S hf) hv
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans ?_)
  rw [mul_mul_mul_comm,mul_pow,← Real.rpow_mul_natCast hl0.le]
  refine mul_le_mul (by nlinarith [sq_nonneg C]) ?_ (by positivity) (sq_nonneg _)
  rw [← Real.rpow_add_one hl0.ne']
  norm_num

end DeltaShift
end

noncomputable section
open Finset Filter DeltaMean
open scoped Classical
namespace DeltaShift

lemma a_mul (m n : ℕ) (hc : m.Coprime n) : a (m*n) = a m * a n := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [a]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [a]
  unfold a tau
  rw [DeltaProof.raw m n hm hn hc, Int.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_mul_div_comm]

lemma sum_inject {ι κ : Type} {s : Finset ι} {t : Finset κ} {f : ι → ℝ} {g : κ → ℝ}
    (i : ι → κ) (hi : Set.InjOn i s) (ht : ∀ n ∈ s, i n ∈ t)
    (he : ∀ n ∈ s, f n = g (i n)) (hg : ∀ m ∈ t, 0 ≤ g m) :
    ∑ n ∈ s, f n ≤ ∑ m ∈ t, g m := by
  classical
  have hs : s.image i ⊆ t := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    exact ht n hn
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun m h _ => hg m h))
  rw [sum_image hi]
  exact (sum_congr rfl he).le

def remSet (H z d h : ℕ) (Q : Finset ℕ) :=
  (Icc 1 H).filter fun m => coarse z m ∧ d*m ≤ H ∧ missed Q (d*m+h)

lemma group_bound {H z h : ℕ} {Q S U : Finset ℕ} {D R : ℕ → ℕ}
    (hs : ∀ n ∈ S, D n ∈ U ∧ R n ∈ remSet H z (D n) h Q ∧
       D n * R n = n ∧ (D n).Coprime (R n)) :
    ∑ n ∈ S, |a n| ≤ ∑ d ∈ U, |a d| * ∑ m ∈ remSet H z d h Q, |a m| := by
  let T := U.sigma fun d => remSet H z d h Q
  let i := fun n => (⟨D n,R n⟩ : (_ : ℕ) × ℕ)
  let g := fun x : (_ : ℕ) × ℕ => |a x.1| * |a x.2|
  have hi : Set.InjOn i S := by
    intro n hn m hm he
    exact (hs n hn).2.2.1.symm.trans ((congrArg (fun x : (_ : ℕ) × ℕ => x.1*x.2) he).trans
      (hs m hm).2.2.1)
  have ht : ∀ n ∈ S, i n ∈ T := fun n hn => mem_sigma.mpr ⟨(hs n hn).1,(hs n hn).2.1⟩
  have hv : ∀ n ∈ S, |a n| = g (i n) := by
    intro n hn
    change |a n| = |a (D n)| * |a (R n)|
    rw [← abs_mul,← a_mul _ _ (hs n hn).2.2.2,(hs n hn).2.2.1]
  refine (sum_inject i hi ht hv (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq ?_
  unfold T
  rw [sum_sigma]
  exact sum_congr rfl fun d _ => (mul_sum (remSet H z d h Q) (fun m => |a m|) |a d|).symm

lemma small_good {H z h : ℕ} {S U Q : Finset ℕ} {D R : ℕ → ℕ} {α C : ℝ}
    (hD : PrimeBound) (hl : 16 ≤ Real.log H) (hc : 0 < C)
    (hh : 1 ≤ h) (hh' : h ≤ H)
    (hz : z ≤ H) (hz' : z = ⌊Real.exp (Real.log H^(1-α))⌋₊)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ p ≤ z) (hsieve : localSieve H Q)
    (hu : ∀ d ∈ U, 1 ≤ d ∧ (d:ℝ) ≤ Real.exp (Real.log H/4))
    (hs : ∀ n ∈ S, D n ∈ U ∧ R n ∈ remSet H z (D n) h Q ∧
       D n * R n = n ∧ (D n).Coprime (R n))
    (hmass : ∑ d ∈ U, |a d|/d ≤ C * Real.log H ^ (151/200:ℝ))
    (ha : α ≤ 1/500) :
    ∑ n ∈ S, |a n| ≤ 18*C*H*Real.log H ^ (-(6/5):ℝ) := by
  have hl0 : 0 < Real.log H := by linarith
  have hl1 : 1 ≤ Real.log H := by linarith
  let A := 18*(H:ℝ)*Real.log H^(α-99/50)
  have ha0 : 0 ≤ A := by unfold A; positivity
  have he (d : ℕ) (hd : d ∈ U) : |a d| * ∑ m ∈ remSet H z d h Q, |a m| ≤ A * (|a d|/d) := by
    have ht := rough_slice hD hl hh hh' (hu d hd).1 (hu d hd).2 hz hz' hQ hsieve
      (S := remSet H z d h Q) fun m hm => (mem_filter.mp hm).2
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans_eq (by unfold A; ring)
  refine (group_bound hs).trans ((sum_le_sum he).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hmass ha0).trans ?_
  unfold A
  rw [mul_mul_mul_comm, ← Real.rpow_add hl0,show 18*(H:ℝ)*C=18*C*H by ring]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1 (by linarith))
    (by positivity)

lemma thin_abs {H : ℕ} {T : Finset ℕ} {B : ℝ} (hl : 1 ≤ Real.log H)
    (hB : 0 < B) (hm : ∑ n ∈ Icc 1 H, a n^2 ≤ B*H)
    (hT : T ⊆ Icc 1 H) (ht : (T.card:ℝ) ≤ (H:ℝ)/Real.log H^4) :
    ∑ n ∈ T, |a n| ≤ (B+1)*H*Real.log H ^ (-(6/5):ℝ) := by
  have hl0 : 0 < Real.log H := by linarith
  have hs : ∑ n ∈ T, |a n|^2 ≤ B*H := by
    simp only [sq_abs]
    exact (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)).trans hm
  have hw : ∑ n ∈ T, |a n| ≤ (B+1)*H / Real.log H^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul ht hs
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
    calc
      _ = B * ((H:ℝ)/Real.log H^2)^2 := by field_simp
      _ ≤ (B+1)^2 * ((H:ℝ)/Real.log H^2)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg B]) (sq_nonneg _)
      _ = _ := by rw [← mul_pow, ← mul_div_assoc]
  refine hw.trans ?_
  rw [div_eq_mul_inv,← Real.rpow_natCast,← Real.rpow_neg hl0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))
    (by positivity)

end DeltaShift
end

noncomputable section
open Finset Filter DeltaMean
open scoped Classical
namespace DeltaShift

def rareSet (H : ℕ) (P : ℕ → Prop) := (Icc 1 H).filter fun n => ¬ P n

structure Factors (H z Y : ℕ) (P : ℕ → Prop) (D R : ℕ → ℕ) : Prop where
  decomposition : ∀ n : ℕ, 1 ≤ n → 1 ≤ D n ∧ coarse z (R n) ∧
    D n * R n = n ∧ (D n).Coprime (R n)
  preserved : ∀ n, 1 ≤ n → P (D n) → P n
  limit : (Y:ℝ) ≤ Real.exp (Real.log H/4)
  tail : (((Icc 1 H).filter fun n => Y ≤ D n).card:ℝ) ≤ (H:ℝ)/Real.log H^4

lemma family_sub {η : ℝ} {H : ℕ} {S T : Finset ℕ}
    (hf : family η H T) (hs : S ⊆ T) : family η H S := by
  obtain ⟨J,P,hj,hp,hc⟩ := hf
  exact ⟨J,P,hj,hp,fun n hn => hc n (hs hn)⟩

lemma factor_range {H z Y : ℕ} {P : ℕ → Prop} {D R : ℕ → ℕ} (hf : Factors H z Y P D R)
    {n : ℕ} (hn : n ∈ rareSet H P) {h : ℕ} {Q : Finset ℕ}
    (hq : missed Q (n+h)) (hy : ¬ Y ≤ D n) :
    D n ∈ (rareSet H P).filter (fun d => d < Y) ∧ R n ∈ remSet H z (D n) h Q ∧
      D n * R n = n ∧ (D n).Coprime (R n) := by
  obtain ⟨hn,hnt⟩ := mem_filter.mp hn
  obtain ⟨hn1,hnH⟩ := mem_Icc.mp hn
  obtain ⟨hd,hr,he,hc⟩ := hf.decomposition n hn1
  have hd' := (Nat.le_mul_of_pos_right (D n) hr.1).trans (he.le.trans hnH)
  have hr' := (Nat.le_mul_of_pos_left (R n) hd).trans (he.le.trans hnH)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hd'⟩,mt (hf.preserved n hn1) hnt⟩,
    lt_of_not_ge hy⟩,mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.1,hr'⟩,hr,he.le.trans hnH,?_⟩,he,hc⟩
  rwa [he]

lemma rare_split {H Y h : ℕ} {P : ℕ → Prop} {D R : ℕ → ℕ} {η α B C : ℝ}
    (hD : PrimeBound) (hl : 16 ≤ Real.log H) (hc : 0 < C) (hb : 0 < B)
    (hh : 1 ≤ h) (hh' : h ≤ H)
    (ha : α ≤ 1/500) (hz : ceiling α H ≤ H) (hsieve : localSieve H (window α H))
    (hf : Factors H (ceiling α H) Y P D R)
    (hrare : family η H (rareSet H P))
    (hm : ∑ n ∈ Icc 1 H, a n^2 ≤ B*H)
    (hmass : ∀ S : Finset ℕ, S ⊆ Icc 1 H → family η H S →
      ∑ d ∈ S, |a d|/d ≤ C * Real.log H ^ (151/200:ℝ))
    {S : Finset ℕ} (hs : S ⊆ rareSet H P) (hmq : ∀ n ∈ S, missed (window α H) (n+h)) :
    ∑ n ∈ S, |a n| ≤ (B+1+18*C)*H*Real.log H ^ (-(6/5):ℝ) := by
  let U := (rareSet H P).filter fun d => d < Y
  have hu : U ⊆ rareSet H P := filter_subset _ _
  have hU : U ⊆ Icc 1 H := hu.trans (filter_subset _ _)
  have h1 (d : ℕ) (hd : d ∈ U) : 1 ≤ d ∧ (d:ℝ) ≤ Real.exp (Real.log H/4) :=
    ⟨(mem_Icc.mp (hU hd)).1,(Nat.cast_le.mpr (mem_filter.mp hd).2.le).trans hf.limit⟩
  have hQ : ∀ p ∈ window α H, Nat.Prime p ∧ p ≤ ceiling α H :=
    fun p hp => ⟨(window_mem.mp hp).1,(window_mem.mp hp).2.2⟩
  have hlarge : S.filter (fun n => Y ≤ D n) ⊆ (Icc 1 H).filter fun n => Y ≤ D n :=
    filter_subset_filter _ (hs.trans (filter_subset _ _))
  rw [← sum_filter_add_sum_filter_not S (fun n => Y ≤ D n)]
  have h2 := thin_abs (by linarith : 1 ≤ Real.log H) hb hm (hlarge.trans (filter_subset _ _))
    ((Nat.cast_le.mpr (card_le_card hlarge)).trans hf.tail)
  have h3 := small_good (S := S.filter (fun n => ¬ Y ≤ D n))
    hD hl hc hh hh' hz (hz' := rfl) hQ hsieve h1
    (fun n hn => factor_range hf (hs (mem_filter.mp hn).1) (hmq n (mem_filter.mp hn).1)
      (mem_filter.mp hn).2) (hmass U hU (family_sub hrare hu)) ha
  exact (add_le_add h2 h3).trans_eq (by ring)

theorem rare_bound (hD : PrimeBound) (hm : DeltaTransfer.MertensUpper)
    {η α : ℝ} (he : η/8+3*DeltaTransfer.total*η ≤ 1/100)
    (hα : 0 < α) (ha : α ≤ 1/500) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ H : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ∀ (P : ℕ → Prop) (Y : ℕ) (D R : ℕ → ℕ), Factors H (ceiling α H) Y P D R →
      family η H (rareSet H P) → ∀ S ⊆ rareSet H P, (∀ n ∈ S, missed (window α H) (n+h)) →
      ∑ n ∈ S, |a n| ≤ B*H*Real.log H ^ (-(6/5):ℝ) := by
  obtain ⟨B,hb,hmean⟩ := delta_mean
  obtain ⟨C,hc,hmass⟩ := family_abs hD hm he
  refine ⟨B+1+18*C,by positivity,?_⟩
  filter_upwards [hmass,window_sieve hα ha,log_atTop.eventually_ge_atTop 16]
    with H hmass hsieve hl h hh hh' P Y D R hf hrare S hs hmq
  exact rare_split hD hl hc hb hh hh' ha (ceiling_le hα (hh.trans hh') (by linarith))
    hsieve hf hrare (hmean H) hmass hs hmq

end DeltaShift
end
