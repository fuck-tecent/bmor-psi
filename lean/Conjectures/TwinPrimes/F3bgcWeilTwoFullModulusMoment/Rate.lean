import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Entries
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Tensor
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Witness
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Ranks

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action

variable {I J : Type} [Fintype I] {r : Radius} {d Q : ℕ} {p q : ℝ}


def wt (w : I → ℕ) (m : Index I) : ℕ := ∑ i, w i * m i

variable {w : I → ℕ}

lemma wt_add (w : I → ℕ) (m n : Index I) : wt w (m+n) = wt w m + wt w n := by
  simp [wt, mul_add, sum_add_distrib]

lemma wt_mul (w : I → ℕ) (b : ℕ) (m : Index I) : wt w (b • m) = b * wt w m := by
  simp [wt, smul_eq_mul, mul_sum, mul_left_comm]

def Sized (w : I → ℕ) (q : ℝ) (Q : ℕ) (e : Expansion 3 I r) : Prop :=
  ∀ j, ‖e.a j‖ ^ Q * q ^ wt w (e.m j) ≤ 1

open Expansion in
lemma sized_product (s : Finset J) (g : J → (I → K) → K) (hq : 1 ≤ q)
    (h : ∀ i ∈ s, ∃ e : Expansion 3 I r, e.fits Q ∧ Sized w q Q e ∧
      ∀ x, ClosedPoint x → e.eval x = g i x) :
    ∃ e : Expansion 3 I r, e.fits Q ∧ Sized w q Q e ∧
      ∀ x, ClosedPoint x → e.eval x = ∏ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨one ..,one_fits,?_,fun x _ => by rw [prod_empty,one_eval]⟩
    intro j
    simp [one,wt]
  | @insert i s hi ih =>
    obtain ⟨e,he,ae,he'⟩ := h i (mem_insert_self ..)
    obtain ⟨f,hf,af,hf'⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨e.joint f 1, e.joint_fits f he hf,?_,fun x hx => ?_⟩
    · rintro ⟨u,v⟩
      change ‖e.a u * f.a v‖ ^ Q * q ^ wt w (e.m u + (1:ℕ) • f.m v) ≤ 1
      rw [one_smul,wt_add,norm_mul,mul_pow,pow_add,mul_mul_mul_comm]
      exact (mul_le_of_le_one_left (by positivity) (ae u)).trans (af v)
    · rw [joint_eval e f _ hx, prod_insert hi,he' x hx]
      simp only [pow_one,hf' x hx]

lemma sized_power {j : ℕ} (hj : j + 1 ≤ d) (hq : 1 ≤ q) {m : Index I}
    (hm : q ^ wt w m ≤ maxDist 3) :
    ‖dworkGamma 3‖ ^ (3^d) * q ^ wt w ((3^j:ℕ) • m) ≤ 1 := by
  have h : ‖dworkGamma 3‖ ^ 3 * q ^ wt w m ≤ 1 :=
    (mul_le_mul_of_nonneg_left hm (by positivity)).trans (big_rate 3).le
  have h' := pow_le_one₀ (by positivity : 0 ≤ ‖dworkGamma 3‖ ^ 3 * q ^ wt w m) (n:=3^j) h
  rw [mul_pow, ← pow_mul, ← pow_succ', ← pow_mul, mul_comm (wt w m)] at h'
  rw [wt_mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (norm_nonneg _) (norm_dworkGamma_lt_one (p:=3)).le
      (Nat.pow_le_pow_right (by decide : 0 < 3) hj)) (by positivity)).trans h'

open Expansion in
lemma sized_split (hq : 1 ≤ q) (c : K) (hc : ‖c‖ ≤ 1) (m : Index I)
    (h : good 3 r (total m)) (hm : q ^ wt w m ≤ maxDist 3) (d : ℕ) :
    ∃ e : Expansion 3 I r, e.fits (3^d) ∧ Sized w q (3^d) e ∧
      ∀ x, ClosedPoint x → e.eval x = split 3 d (c * mon m x) := by
  refine sized_product (range d) (fun j x => dworkTheta 3 ((c * mon m x) ^ 3^j)) hq ?_
  intro j hj
  have hj' : j+1 ≤ d := mem_range.mp hj
  have hb : ‖c^3^j‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  refine ⟨theta h.room _ hb (3^j • m), theta_fits h.room _ hb _ ?_,?_,?_⟩
  · rw [total_nsmul,← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hj')
  · intro n
    change ℕ at n
    change ‖(artinHasseCoeff 3 n : K) * (dworkGamma 3 * c^3^j)^n‖ ^ (3^d) *
      q ^ wt w (n • ((3^j : ℕ) • m)) ≤ 1
    have ht : ‖(artinHasseCoeff 3 n : K) * (dworkGamma 3 * c^3^j)^n‖ ≤ ‖dworkGamma 3‖ ^ n := by
      rw [norm_mul,norm_pow,norm_mul]
      exact (mul_le_of_le_one_left (by positivity) (norm_artinHasseCoeff_le_one _)).trans
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) hb) _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity)).trans ?_
    rw [wt_mul w n, mul_comm n (wt _ _), pow_mul, ← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    exact pow_le_one₀ (by positivity) (sized_power hj' hq hm)
  · intro x hx
    rw [theta_eval,mon_dilate,mul_pow]

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action

variable {I J : Type} [Fintype I] {r : Radius} {d Q : ℕ} {p q : ℝ}

variable {w : I → ℕ}

lemma rate_edge {a : K} {m s u v : Index I} (hQ : 3 ≤ Q)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : q ≤ p ^ 3)
    (ha : ‖a‖ ^ Q * q ^ wt w m ≤ 1) (he : u + m = Q • v + s) :
    ‖a‖ * q ^ wt w v ≤ p ^ wt w u := by
  have hm := congrArg (wt w) he
  rw [wt_add, wt_add, wt_mul] at hm
  apply le_of_pow_le_pow_left₀ (show Q ≠ 0 by omega) (by positivity)
  rw [mul_pow, ← pow_mul, mul_comm (wt w v)]
  calc
    _ ≤ ‖a‖ ^ Q * q ^ (wt w m + wt w u) := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hq (by omega)) (by positivity)
    _ ≤ q ^ wt w u := by
      rw [pow_add,← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) ha
    _ ≤ _ := by
      rw [← pow_mul, mul_comm (wt w u), pow_mul]
      exact pow_le_pow_left₀ (by positivity)
        (hq'.trans (pow_le_pow_right₀ hp hQ)) _

lemma rate_entry (e : Expansion 3 I r) (hQ : 3 ≤ Q) (he : e.fits Q)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : q ≤ p ^ 3)
    (ha : Sized w q Q e) (s u v : Index I) :
    ‖matrixEntry (e.act s hQ) v u‖ * q ^ wt w v ≤ p ^ wt w u := by
  rw [act_entry e hQ he, collect, ← le_div_iff₀ (by positivity)]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro j
  rw [le_div_iff₀ (by positivity)]
  split
  next h => exact rate_edge hQ hp hq hq' (ha j) h
  next => simp only [norm_zero,zero_mul]; positivity

variable [Fintype J] {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I}

lemma Realization.rate (R : Realization hd a W r)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hq' : q ≤ p ^ 3)
    (hw : ∀ j, q ^ wt w (W j) ≤ maxDist 3) (s u v : Index I) :
    ‖matrixEntry (R.e.act s (p_le 3 hd)) v u‖ * q ^ wt w v ≤ p ^ wt w u := by
  obtain ⟨e,he,ha,he'⟩ := sized_product univ
    (fun j x => Expansion.split 3 d (lift 3 d 1 (a j) * mon (W j) x)) hq
    (fun j _ => sized_split hq _ (lift_bound _) _ (R.goodDeg j) (hw j) d)
  suffices ht : matrixEntry (R.e.act s (p_le 3 hd)) v u =
      matrixEntry (e.act s (p_le 3 hd)) v u by
    rw [ht]
    exact rate_entry e _ he hp hq hq' ha s u v
  rw [act_entry _ _ R.realizes.1, act_entry _ _ he]
  apply collect_agree _ _ _ _ (expansion_sum _) (expansion_sum _)
  intro x hx
  have h : R.e.eval x = e.eval x := (R.realizes.2 x hx).trans (he' _ hx).symm
  have hmon (m : Index I) : mon (u + m) x = mon u x * mon m x := by
    simp [mon, pow_add, prod_mul_distrib]
  simp_rw [hmon, mul_left_comm _ (mon u x), tsum_mul_left]
  exact congrArg (mon u x * ·) h

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action

variable {I J : Type} [Fintype I] {r : Radius} {d Q : ℕ} {p q : ℝ}


def Rate (w : I → ℕ) (q C : ℝ) (x : Index I → K) := ∀ u, ‖x u‖ * q ^ wt w u ≤ C

def Fast (w : I → ℕ) (q : ℝ) (x : Index I → K) := ∃ C : ℝ, 0 ≤ C ∧ Rate w q C x

variable {w : I → ℕ} {C B : ℝ} {x : Index I → K}

lemma Rate.mono (hx : Rate w q C x) (hc : C ≤ B) : Rate w q B x :=
  fun u => (hx u).trans hc

lemma Rate.smul (hx : Rate w q C x) (z : K) :
    Rate w q (‖z‖ * C) (z • x) := by
  intro u
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx u) (norm_nonneg _)

lemma rate_matrix (hq : 1 ≤ q) (T : Op 3 I r) {f : TSeries 3 I r}
    (hx : Rate w p C f) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : ∀ u v, ‖matrixEntry T v u‖ * q ^ wt w v ≤ B * p ^ wt w u) :
    Rate w q (B*C) (T f) := by
  intro v
  let l : Dual I r := (WeightedC0.coordCLM (p := 3) (w := rad 3 r) v).comp T
  have he : HasSum (fun u => f u * matrixEntry T v u) (T f v) := dual_expand l f
  rw [← he.tsum_eq, ← le_div_iff₀ (by positivity)]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
  intro u
  rw [le_div_iff₀ (by positivity),norm_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (h u v) (norm_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hx u) hB

variable {f : TSeries 3 I r}

lemma rate_series {A : Type} (T : A → Op 3 I r)
    (hq : 1 ≤ q) (hC : 0 ≤ C) (hh : ∀ i, Rate w q C (T i f)) :
    Rate w q C ((∑' i, T i) f) := by
  by_cases hs : Summable T
  · intro v
    let l : Op 3 I r →L[K] K := (WeightedC0.coordCLM (p := 3) (w := rad 3 r) v).comp
      (ContinuousLinearMap.apply K (TSeries 3 I r) f)
    have he : HasSum (fun i => T i f v) ((∑' i, T i) f v) :=
      hs.hasSum.map l.toLinearMap.toAddMonoidHom l.continuous
    rw [← he.tsum_eq, ← le_div_iff₀ (by positivity)]
    exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
      fun i => (le_div_iff₀ (by positivity)).mpr (hh i v)
  · rw [tsum_eq_zero_of_not_summable hs]
    intro v
    simpa using hC

lemma rate_mov (hq : 1 ≤ q) (hf : Rate w q C f) (hC : 0 ≤ C)
    (a : K) (m : Index I) (hB : 0 ≤ B) (ha : ‖a‖ * q ^ wt w m ≤ B) :
    Rate w q (B*C) ((a • mov 3 r m) f) := by
  apply rate_matrix hq _ hf hC hB
  intro u v
  change ‖a * mov 3 r m (basic 3 r u) v‖ * q ^ wt w v ≤ _
  rw [mov_basic,basic,WeightedC0.single_apply]
  split
  next he =>
    rw [he,mul_one,wt_add,pow_add,mul_comm (q^wt w u),← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  next => rw [mul_zero,norm_zero,zero_mul]; positivity

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action

variable {I J : Type} [Fintype I] {r : Radius} {d Q : ℕ} {p q : ℝ}

variable {w : I → ℕ} {C : ℝ} {f : TSeries 3 I r}

lemma rate_correction (hq : 1 ≤ q) (hf : Rate w q C f) (hC : 0 ≤ C)
    {a : K} (ha : ‖a‖ ≤ 1) {m : Index I} (hw : q ^ wt w m ≤ maxDist 3) :
    Rate w q (‖dworkGamma 3‖ * C) (correction r a m f) := by
  refine rate_series _ hq (by positivity) ?_
  intro j
  apply rate_mov hq hf hC _ _ (norm_nonneg _)
  rw [norm_mul,norm_pow,wt_mul,mul_comm ((3:ℕ)^(j+1)),pow_mul]
  exact (mul_le_mul (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) ha)) (pow_le_pow_left₀ (by positivity) hw _)
      (by positivity) (norm_nonneg _)).trans (tail_rate j)

variable [Fintype J] {a b : J → K} {W : J → Index I}

lemma rate_adjust (hq : 1 ≤ q) (hf : Rate w q C f) (hC : 0 ≤ C)
    (ha : ∀ j, ‖a j‖ ≤ 1) (hw : ∀ j, q ^ wt w (W j) ≤ maxDist 3)
    (hb : ∀ j, ‖a j - b j‖ * q ^ wt w (W j) ≤ 1) :
    Rate w q (‖dworkGamma 3‖ * C) (adjust r a b W f) := by
  have he : adjust r a b W =
      ∑' j, (correction r (a j) (W j) + point r (a j - b j) (W j)) :=
    (tsum_fintype _).symm
  rw [he]
  refine rate_series _ hq (by positivity) ?_
  intro j
  have h₁ := rate_correction hq hf hC (ha j) (hw j)
  have h₂ : Rate w q (‖dworkGamma 3‖ * C) (point r (a j - b j) (W j) f) := by
    apply rate_mov hq hf hC _ _ (norm_nonneg _)
    rw [norm_mul, mul_assoc]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb j)
  intro u
  change ‖correction r (a j) (W j) f u + point r (a j - b j) (W j) f u‖ * _ ≤ _
  rw [← le_div_iff₀ (by positivity)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((le_div_iff₀ (by positivity)).mpr (h₁ u)) ((le_div_iff₀ (by positivity)).mpr (h₂ u)))

lemma gamma_factorial (n : ℕ) : ‖(n.factorial : K)⁻¹‖ * ‖dworkGamma 3‖ ^ n ≤ 1 := by
  have hf := norm_div_factorial_le (1:K) n
  rw [one_pow,one_div,norm_one,one_mul] at hf
  have he : stretch 3 * ‖dworkGamma 3‖ = 1 := by
    rw [stretch,norm_dworkGamma,← Real.rpow_add (by norm_num : (0:ℝ) < (3:ℕ)),
      neg_div,add_neg_cancel,Real.rpow_zero]
  refine (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ ‖dworkGamma 3‖ ^ n)).trans ?_
  change stretch 3 ^ n * _ ≤ _
  rw [← mul_pow,he,one_pow]

lemma rate_exp (hq : 1 ≤ q) (hf : Rate w q C f) (hC : 0 ≤ C) (T : Op 3 I r)
    (ht : ∀ {x : TSeries 3 I r} {B : ℝ}, Rate w q B x → 0 ≤ B →
      Rate w q (‖dworkGamma 3‖ * B) (T x)) :
    Rate w q C (NormedSpace.exp T f) := by
  let : NormOneClass (Op 3 I r) := op_one _ _ _
  rw [NormedSpace.exp_eq_tsum K]
  refine rate_series _ hq hC ?_
  intro n
  have hh (m : ℕ) : Rate w q (‖dworkGamma 3‖ ^ m * C) ((T ^ m) f) := by
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      rw [pow_succ',pow_succ',mul_assoc]
      exact ht ih (by positivity)
  refine ((hh n).smul (n.factorial : K)⁻¹).mono ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hC (gamma_factorial _)

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action

variable {I J : Type} [Fintype I] {r : Radius} {d Q : ℕ} {p q : ℝ}

variable {w : I → ℕ} {C : ℝ} {f : TSeries 3 I r}

lemma fast_seed (w : I → ℕ) (r : Radius) :
    ∃ p : ℝ, 1 < p ∧ ∀ f : TSeries 3 I r, Fast w p f := by
  have h : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ i, x ^ w i < r.r := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun x : ℝ => x ^ w i := by fun_prop
    exact hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using r.hi))
  obtain ⟨p,hp,he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x from self_mem_nhdsWithin).and h).exists
  refine ⟨p,hp,fun f => ⟨‖f‖,norm_nonneg _,fun u => ?_⟩⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (WeightedC0.term_le_norm f u)
  change p ^ wt w u ≤ r.r ^ (3 * total u)
  refine le_trans ?_ (pow_le_pow_right₀ r.hi.le (show total u ≤ 3 * total u by omega))
  rw [wt,total, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (he i).le _

lemma Fast.shrink {x : Index I → K} (hf : Fast w p x) (hq : 1 ≤ q) (h : q ≤ p) : Fast w q x := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun i => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _)
    (norm_nonneg _)).trans (hf i)⟩

lemma Fast.smul {x : TSeries 3 I r} (hf : Fast w p x) (z : K) : Fast w p (z • x) := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨_,by exact mul_nonneg (norm_nonneg _) hC,hf.smul z⟩

variable [Fintype J] {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I}
   (R : Realization hd a W r) (T : Finset I) (h : I) (S : Finset I)

lemma Realization.fast_step (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : q ≤ p ^ 3)
    (hw : ∀ j, q ^ wt w (W j) ≤ maxDist 3) (hf : Fast w p f) :
    Fast w q (R.logOp T h S f) := by
  unfold logOp Reduction.logL
  rw [smul_apply]
  apply Fast.smul
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨1*C,by positivity,rate_matrix hq _ hf hC zero_le_one ?_⟩
  intro u v
  rw [one_mul]
  exact R.rate hp hq hpq hw _ u v

variable {b : J → K} (hb : near r (fun j => lift 3 d 1 (a j)) b W)
    {z : K} {k : ℕ} {P : Op 3 I r}

lemma Realization.fast_before (hq : 1 ≤ q) (hw : ∀ j, q ^ wt w (W j) ≤ maxDist 3)
    (hs : StableSplit ((1 - z • R.logConjugated T h hb S)^k) P)
    (hf : f ∈ spectralPart (R.logConjugated T h hb S) z k) :
    Fast w q (((R.gauge hb)⁻¹).val f) := by
  let U := R.logConjugated T h hb S
  let A := ((R.gauge hb)⁻¹).val
  have hi (x) : A (U x) = R.logOp T h S (A x) := by
    have ht : A * U = R.logOp T h S * A := by
      unfold U A logConjugated
      rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
    exact DFunLike.congr_fun ht x
  obtain ⟨p,hp,he⟩ := fast_seed w r
  have step (n : ℕ) (x : TSeries 3 I r) (hx : x ∈ spectralPart U z k) :
      Fast w (min q (p^(3^n:ℕ))) (A x) := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero,pow_one]
      exact (he _).shrink (le_min hq hp.le) (min_le_right _ _)
    | succ n ih =>
      have hy := ih _ (hs.inverse_mem x)
      have ht : A x = R.logOp T h S (A (spectralInverse U P z k x)) := by
        rw [← hi,hs.spectral_right,(hs.mem_part _).mp hx]
      rw [ht]
      refine R.fast_step T h S (le_min hq (one_le_pow₀ hp.le))
        (le_min hq (one_le_pow₀ hp.le)) ?_ ?_ hy
      · rcases le_total q (p^(3^n:ℕ)) with h₁ | h₁
        · rw [min_eq_left h₁]
          exact (min_le_left _ _).trans (le_self_pow₀ hq (by decide))
        · rw [min_eq_right h₁,pow_succ, pow_mul]
          exact min_le_right _ _
      · exact fun j => (pow_le_pow_left₀ (le_trans zero_le_one
          (le_min hq (one_le_pow₀ hp.le))) (min_le_left _ _) _).trans (hw j)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt q hp
  have hn' : q ≤ p^(3^n:ℕ) := hn.le.trans
    (pow_le_pow_right₀ hp.le ((Nat.lt_two_pow_self (n:=n)).le.trans
      (Nat.pow_le_pow_left (by decide) n)))
  simpa only [min_eq_left hn'] using step n f hf

end
end FullMoment.Germ

namespace FullMoment.Germ
open Finset Dwork Filter Topology TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section
open Action

variable {I J : Type} [Fintype I] {r : Radius} {d Q : ℕ} {p q : ℝ}

variable [Fintype J] {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I} {w : I → ℕ}
   (R : Realization hd a W r) (T : Finset I) (h : I) (S : Finset I)
   {b : J → K} (hb : near r (fun j => lift 3 d 1 (a j)) b W)
   {z : K} {k : ℕ} {P : Op 3 I r} {f : TSeries 3 I r}

lemma Realization.fast_spectral (hq : 1 ≤ q)
    (hw : ∀ j, q ^ wt w (W j) ≤ maxDist 3)
    (hc : ∀ j, ‖lift 3 d 1 (a j) - b j‖ * q ^ wt w (W j) ≤ 1)
    (hs : StableSplit ((1 - z • R.logConjugated T h hb S)^k) P)
    (hf : f ∈ spectralPart (R.logConjugated T h hb S) z k) :
    Fast w q f := by
  obtain ⟨C,hC,hf'⟩ := R.fast_before T h S hb hq hw hs hf
  have he : (R.gauge hb).val (((R.gauge hb)⁻¹).val f) = f := by
    change ((R.gauge hb).val * ((R.gauge hb)⁻¹).val) f = f
    rw [Units.mul_inv]
    rfl
  refine ⟨C,hC,?_⟩
  rw [← he]
  exact rate_exp hq hf' hC (adjust r (fun j => lift 3 d 1 (a j)) b W)
    (fun hx hB => rate_adjust hq hx hB (fun _ => lift_bound _) hw hc)

end
end FullMoment.Germ

namespace FullMoment.Forms
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)} {z : K} {d k : ℕ}


variable {w : I → ℕ} {q : ℝ}

def ClearFast (w : I → ℕ) (q : ℝ) (T R : Finset I) (b : J → K) (W : J → Index I)
    (e : Order I) (d : ℕ) : Prop :=
  ∀ n < d, ∀ x ∈ daggerCycles T R b W e n, (∀ s, Fast w q (x s)) →
    x ∈ daggerBoundaries T R b W e n

def HasRate (w : I → ℕ) (q : ℝ) (U : FredFamily (weights I r)) : Prop :=
  ∀ {P : FredFamily (weights I r)} {z : K} {k : ℕ}, Splits U P z k →
    ∀ S, ∀ f ∈ spectralPart (U S) z k, Fast w q f

lemma Compatible.fast_exact (hc : Compatible U T R b W e) (hg : Gains U)
    {z : K} {P : FredFamily (weights I r)} (hs : Splits U P z k)
    (hr : HasRate w q U) {n : ℕ} (h : ClearFast w q T R b W e n) (d : ℕ) (hd : d < n) :
    Coh.ExactAt (spectralDiff hc z k) d := by
  intro x hx
  have hx' : raw I r d (toSpace U z k d x) ∈ daggerCycles T R b W e d := by
    refine ⟨r,toSpace U z k d x,?_,rfl⟩
    rw [LinearMap.mem_ker,← spectral_natural hc,hx,map_zero]
  obtain ⟨l,hl,hx''⟩ := (daggerBoundary_iff _).mp (h d hd _ hx' (fun s => hr hs s.val _ (x s).property))
  obtain ⟨n,hn⟩ := hc.cross_boundary hg hl d _ hx''
  cases d with
  | zero =>
    rw [Coh.boundaries,Submodule.mem_bot] at hn ⊢
    rw [← pullBack_self hs n 0 x,hn,map_zero]
  | succ d =>
    obtain ⟨y,hy⟩ := hn
    refine ⟨pullBack hs n d y,?_⟩
    rw [spectralDiff,← pullBack_natural,hy,pullBack_self]

theorem Compatible.fast_sign (hc : Compatible U T R b W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hz : z ≠ 0)
    (hn : Fintype.card I = d+1) (hr : HasRate w q U) (h : ClearFast w q T R b W e (d+1)) :
    0 ≤ (-1 : ℤ)^(d+1) * wedgeWeight U z ∧
    (Witness U (entries r T R b W e) z d → 0 < (-1 : ℤ)^(d+1) * wedgeWeight U z) := by
  obtain ⟨m,hm⟩ := wedge_splits U hu {z} (by simpa using hz)
  obtain ⟨Q,g,hh⟩ := hm (m+1) (Nat.le_succ _)
  obtain ⟨hf,ht⟩ := hh z (mem_singleton_self z)
  have hs := g ⟨z,mem_singleton_self z⟩
  have hex := hc.fast_exact hg hs hr (n := Fintype.card I) (by rwa [hn])
  have he := wedge_top (spectral_squared hc z (m+1)) hex
  rw [hn] at he
  rw [ht,he]
  refine ⟨by positivity,fun hw => ?_⟩
  have hpos := Witness.top hc.commutes hs hn (Nat.succ_pos _) hw
  exact Nat.cast_pos.mpr hpos


end
end FullMoment.Forms
