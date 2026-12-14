import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.SlopeSampling
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.ShiftIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.PostgrhKloostermanWeilAndBilinearFkm.LargeIntervals

section

open Finset KloostermanProof KloostermanWindow
namespace KloostermanMoment
variable {p : ℕ} [NeZero p] [Fact p.Prime]

noncomputable def sliceRows (a : ZMod p) (I : Finset ℕ) (b : ℕ → ℂ) (m : ZMod p) :=
  ∑ i∈I, b i * twoFrequency m (a*(i:ZMod p))

noncomputable def sliceMixed (I : Finset ℕ) (b : ℕ → ℂ) (s : ZMod p) :=
  ∑ z ∈ I ×ˢ I, (b z.1 * star (b z.2)) * sliceEntry z s

private theorem slice_expand (a h : ZMod p) (I : Finset ℕ) (b : ℕ → ℂ)
    (R : ℕ → ℕ → ℂ)
    (hr : ∀ i ∈ I, ∀ j ∈ I, (∑ m, ZMod.stdAddChar (h*m) *
      (twoFrequency m (a*(i:ZMod p)) * star (twoFrequency m (a*(j:ZMod p))))) = (p:ℂ)*(R i j - 1)) :
    ‖wedgeTrace (sliceRows a I b) h‖ ≤ ‖∑ i ∈ I, b i * ∑ j ∈ I, star (b j) * R i j‖ +
      (∑ i ∈ I, ‖b i‖)^2 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have he : wedgeTrace (sliceRows a I b) h =
      (∑ i ∈ I, b i * ∑ j ∈ I, star (b j)*R i j) -
        (∑ i ∈ I, b i) * star (∑ j ∈ I, b j) := by
    unfold wedgeTrace sliceRows
    rw [div_eq_iff hp, sub_mul]
    simp only [star_sum, star_mul, sum_mul]
    simp only [mul_sum]
    simp only [sum_mul]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    calc
      _ = b i * star (b j) * ∑ m, ZMod.stdAddChar (h*m) *
          (twoFrequency m (a*(i:ZMod p)) * star (twoFrequency m (a*(j:ZMod p)))) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        ring
      _ = _ := by rw [hr i hi j hj]; ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [norm_mul, norm_star, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _

theorem slice_origin (a : ZMod p) (ha : a≠0) (I : Finset ℕ) (b : ℕ → ℂ)
    (hi : ∀ i∈I, i<p) (hb : ∀ i∈I, ‖b i‖ ≤ 1) :
    ‖wedgeTrace (sliceRows a I b) 0‖ ≤ (p:ℝ)*I.card + I.card^2 := by
  have he (i : ℕ) (hi' : i∈I) (j : ℕ) (hj' : j∈I) : (a*(i:ZMod p) = a*(j:ZMod p)) ↔ i=j := by
    rw [mul_right_inj' ha]
    refine ⟨fun hh => ?_, fun hh => by rw [hh]⟩
    simpa only [ZMod.val_natCast_of_lt (hi i hi'), ZMod.val_natCast_of_lt (hi j hj')]
      using congrArg ZMod.val hh
  refine (slice_expand a 0 I b (fun i j => if i=j then (p:ℂ) else 0)
    (fun i hi' j hj' => by simp only [wedge_zero, he i hi' j hj'])).trans (add_le_add ?_ ?_)
  · rw [mul_comm]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ _i ∈ I, (p:ℝ)) ?_ ?_)
    · refine sum_le_sum fun i hi' => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left hi', norm_mul, norm_star,
        Complex.norm_natCast]
      exact (mul_le_of_le_one_left (by positivity) (hb i hi')).trans
        (mul_le_of_le_one_left (by positivity) (hb i hi'))
    simp [nsmul_eq_mul]
  apply pow_le_pow_left₀ (by positivity)
  simpa using sum_le_sum (s := I) hb

theorem slice_nonzero (a h : ZMod p) (ha : a≠0) (hh : h≠0) (I : Finset ℕ)
    (b : ℕ → ℂ) (hi : ∀ i∈I, (i : ZMod p) ≠ 0) (hb : ∀ i∈I, ‖b i‖ ≤ 1) :
    ‖wedgeTrace (sliceRows a I b) h‖ ≤ ‖sliceMixed I b (-a/h)‖ + I.card^2 := by
  have hr (i : ℕ) (hi' : i∈I) (j : ℕ) (hj' : j∈I) :
      (∑ m, ZMod.stdAddChar (h*m) * (twoFrequency m (a*(i:ZMod p)) * star (twoFrequency m (a*(j:ZMod p))))) =
        (p:ℂ) * (sliceEntry (i,j) (-a/h) - 1) := by
    rw [wedge_nonzero _ _ _ hh (mul_ne_zero ha (hi i hi')) (mul_ne_zero ha (hi j hj'))]
    simp only [sliceEntry, sliceY, sliceX, linearKernel, Nat.cast_add, Nat.cast_mul]
    have he : -(a*(i:ZMod p)+a*(j:ZMod p))/h = (-a/h)*((i:ZMod p)+j) := by ring
    have hk : (a*(i:ZMod p)/h^2)*(a*(j:ZMod p)) = ((i:ZMod p)*j)*(-a/h)^2 := by ring
    rw [he, hk, ← twoFrequency_mul_arguments _ _ _ (pow_ne_zero 2 (div_ne_zero (neg_ne_zero.mpr ha) hh)), one_mul]
  refine (slice_expand a h I b (fun i j => sliceEntry (i,j) (-a/h)) hr).trans (add_le_add ?_ ?_)
  · simp only [sliceMixed, sum_product, mul_sum, mul_assoc, le_refl]
  apply pow_le_pow_left₀ (by positivity)
  simpa using sum_le_sum (s := I) hb

end KloostermanMoment

open Finset KloostermanProof KloostermanWindow
open scoped Pointwise

namespace KloostermanMoment

theorem slice_cut {p : ℕ} [NeZero p] [Fact p.Prime]
    (a : ZMod p) (M N : ℕ) (I : Finset ℕ) (α β : ℕ → ℂ)
    (ha : a ≠ 0) (hm : 0 < M) (hmp : M < p) (hnp : N < p)
    (hi : I ⊆ Icc 1 N) (hα : ∀ m ∈ Icc 1 M, ‖α m‖ ≤ 1) :
    let U := fourStepWindow p (smoothingLength p M)
    let F := sliceRows a I β
    ‖∑ n ∈ I, ∑ m ∈ Icc 1 M,
        α m * β n * KloostermanWindow.kernel (a*(m : ZMod p)*(n : ZMod p)) 1‖^2 ≤
      32*(M : ℝ)^2*(‖wedgeTrace F 0‖ + ∑ h ∈ (U-U).erase 0, ‖wedgeTrace F h‖) := by
  let β' (n : ℕ) : ℂ := if n ∈ I then β n else 0
  have hfilter : (Icc 1 N).filter (fun n => n ∈ I) = I := by
    ext n
    exact mem_filter.trans ⟨fun h => h.2, fun hn => ⟨hi hn, hn⟩⟩
  have hrows : wedgeRows a (windowE p N) (fun j => β' (posRep j)) = sliceRows a I β := by
    funext m
    unfold wedgeRows sliceRows
    rw [← sum_interval_eq_windowE hnp.le
      (fun j : ZMod p => β' (posRep j) * twoFrequency m (a*j))]
    calc
      _ = ∑ n ∈ Icc 1 N, if n ∈ I then β n * twoFrequency m (a*(n : ZMod p)) else 0 := by
        refine sum_congr rfl fun n hn => ?_
        obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
        rw [posRep_cast hn1 (hnN.trans hnp.le)]
        by_cases hnI : n ∈ I <;> simp [β', hnI]
      _ = _ := by rw [← sum_filter, hfilter]
  have hraw : rawSum a M N α β' = ∑ n ∈ I, ∑ m ∈ Icc 1 M,
      α m * β n * KloostermanWindow.kernel (a*(m : ZMod p)*(n : ZMod p)) 1 := by
    unfold rawSum
    rw [sum_comm]
    calc
      _ = ∑ n ∈ Icc 1 N, if n ∈ I then ∑ m ∈ Icc 1 M,
          α m * β n * KloostermanWindow.kernel (a*(m : ZMod p)*(n : ZMod p)) 1 else 0 := by
        refine sum_congr rfl fun n _ => ?_
        by_cases hnI : n ∈ I <;> simp [β', hnI]
      _ = _ := by rw [← sum_filter, hfilter]
  have h := wedge_long a M N α β' ha hm hmp hnp hα
  dsimp only at h
  rw [hraw, hrows] at h
  exact h

end KloostermanMoment

open Finset KloostermanProof
namespace KloostermanMoment
variable {p : ℕ} [NeZero p] [Fact p.Prime]

omit [Fact p.Prime] in
private theorem slice_align (I : Finset ℕ) (β : ℕ → ℂ) (S : Finset (ZMod p))
    (hb : ∀ i∈I, ‖β i‖≤1) :
    ∃ b : ZMod p → ℂ, (∀ s∈S, ‖b s‖≤1) ∧
      ∑ s∈S, ‖sliceMixed I β s‖ ≤ ∑ z∈I ×ˢ I, ‖∑ s∈S, b s * sliceEntry z s‖ := by
  let G := sliceMixed (p:=p) I β
  let b (s : ZMod p) : ℂ := (‖G s‖ : ℂ)/G s
  have he (s : ZMod p) : (‖G s‖ : ℂ) = b s * G s := by
    by_cases hs : G s = 0
    · simp [hs]
    exact (div_mul_cancel₀ _ hs).symm
  have hnorm : ‖∑ s∈S, b s * G s‖ = ∑ s∈S, ‖G s‖ := by
    simp only [← he, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sum_nonneg (s:=S) (f:=fun s => ‖G s‖) fun _ _ => norm_nonneg _)]
  refine ⟨b, ?_, ?_⟩
  · intro s _
    unfold b
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    by_cases hs : ‖G s‖ = 0
    · simp [hs]
    exact (div_self hs).le
  change (∑ s∈S, ‖G s‖) ≤ _
  rw [← hnorm]
  have hres : (∑ s∈S, b s * G s) =
      ∑ z∈I ×ˢ I, (β z.1 * star (β z.2)) * ∑ s∈S, b s * sliceEntry z s := by
    simp only [G, sliceMixed, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hres]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz => ?_)
  obtain ⟨h1,h2⟩ := mem_product.mp hz
  rw [norm_mul, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (hb _ h1)).trans (hb _ h2))

theorem slice_reindex (a : ZMod p) (ha : a≠0) (J : Finset (ZMod p))
    (hj : ∀ h∈J, h≠0) (I : Finset ℕ) (β : ℕ → ℂ) (hb : ∀ i∈I, ‖β i‖≤1)
    (k L : ℕ) (hk : 0<k) (hl : 0<L) (hkk : k^2<p) (hw : 2*k*L+1<p)
    (hkL : k≤L^2) (hlp : L^2≤p)
    (hi : ∀ i∈I, i∈Icc 1 k ∧ k ≤ i+L) (hc : I.card≤L)
    (D : ℝ) (hd : 1≤D) (hd' : (intervalDivisorCap (p^2):ℝ) ≤ D) :
    ∑ h∈J, ‖sliceMixed I β (-a/h)‖ ≤
      10000*L*D*(Real.sqrt (6*(p:ℝ)*L^3*J.card) + Real.sqrt ((p:ℝ)*Real.sqrt p)*J.card) := by
  let f (h : ZMod p) := -a/h
  let S := J.image f
  have hin : Set.InjOn f J := by
    intro h _ h' _ he
    simp only [f, div_eq_mul_inv, mul_right_inj' (neg_ne_zero.mpr ha), inv_inj] at he
    exact he
  have hs (s : ZMod p) (hs : s∈S) : s≠0 := by
    obtain ⟨h,hh,rfl⟩ := mem_image.mp hs
    exact div_ne_zero (neg_ne_zero.mpr ha) (hj h hh)
  obtain ⟨b,hb',hbnd⟩ := slice_align I β S hb
  have hP (z : ℕ × ℕ) (hz : z∈I ×ˢ I) :
      z.1∈Icc 1 k ∧ z.2∈Icc 1 k ∧ k≤z.1+L ∧ k≤z.2+L := by
    obtain ⟨h1,h2⟩ := mem_product.mp hz
    exact ⟨(hi _ h1).1, (hi _ h2).1, (hi _ h1).2, (hi _ h2).2⟩
  have hcard : (I ×ˢ I).card ≤ L^2 := by rw [card_product, sq]; exact Nat.mul_le_mul hc hc
  have hh := hbnd.trans (slice_sample _ _ k L hk hl hkk hw hkL hlp hP hcard hs b hb' D hd hd')
  unfold S at hh
  rw [sum_image hin, card_image_of_injOn hin] at hh
  exact hh

end KloostermanMoment

namespace KloostermanMoment

theorem slice_scalar (P M L J C X Z S T : ℝ) (hp : 1 ≤ P) (hl : 0 < L)
    (hm : 0 < M) (hlm : L ≤ M) (hmp : M ≤ P) (hj : 0 ≤ J) (hc : 1 ≤ C)
    (hx : 1 ≤ X) (hz : 0 < Z) (hs : 0 ≤ S) (ht : 0 ≤ T) (hZ : Z^2 * X^2 = P)
    (hL : X^8 ≤ L) (hA : L * X^8 ≤ 2 * M) (hB : P^((3 : ℝ)/4) * X^8 ≤ M*L)
    (hJ : J ≤ 4 * (P/M))
    (hT : T ≤ 10000 * L * (C*X) *
      (Real.sqrt (6*P*L^3*J) + Real.sqrt (P*Real.sqrt P)*J))
    (hS : S^2 ≤ 32 * M^2 * (P*L + L^2 + (T + J*L^2))) :
    S ≤ (5000000*C) * M * L * Z := by
  have hp0 : 0 < P := zero_lt_one.trans_le hp
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have hc0 : 0 ≤ C := zero_le_one.trans hc
  have hpower {m n : ℕ} (hmn : m ≤ n) : X^m ≤ X^n := pow_le_pow_right₀ hx hmn
  have hJM : J*M ≤ 4*P := by
    calc
      _ ≤ (4*(P/M))*M := mul_le_mul_of_nonneg_right hJ hm.le
      _ = _ := by rw [mul_assoc, div_mul_cancel₀ _ hm.ne']
  let A := Real.sqrt (6*P*L^3*J)
  let D := Real.sqrt (P*Real.sqrt P)
  have ha0 : 0 ≤ A := Real.sqrt_nonneg _
  have hd0 : 0 ≤ D := Real.sqrt_nonneg _
  have hAscale : A*X^4 ≤ 7*P*L := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg ha0 (by positivity))
      (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    have ha2 : A^2 = 6*P*L^3*J := Real.sq_sqrt (by positivity)
    rw [mul_pow, ha2, ← pow_mul]
    have hJX : (L*X^8)*J ≤ 8*P := by
      calc
        _ ≤ (2*M)*J := mul_le_mul_of_nonneg_right hA hj
        _ = 2*(J*M) := by ring
        _ ≤ _ := by linarith only [hJM]
    calc
      _ = (6*P*L^2)*((L*X^8)*J) := by ring
      _ ≤ (6*P*L^2)*(8*P) := mul_le_mul_of_nonneg_left hJX (by positivity)
      _ ≤ _ := by nlinarith only [show 0 ≤ P^2 * L^2 by positivity]
  have hDpow : D = P^((3 : ℝ)/4) := by
    have he : P * P^(1/2 : ℝ) = P^(1 + 1/2 : ℝ) := by
      rw [Real.rpow_add hp0, Real.rpow_one]
    simp only [D, Real.sqrt_eq_rpow]
    rw [he, ← Real.rpow_mul hp0.le]
    congr 1
    norm_num
  have hBscale : D*J*X^8 ≤ 4*P*L := by
    rw [hDpow]
    calc
      _ = (P^((3 : ℝ)/4)*X^8)*J := by ring
      _ ≤ (M*L)*J := mul_le_mul_of_nonneg_right hB hj
      _ = L*(J*M) := by ring
      _ ≤ L*(4*P) := mul_le_mul_of_nonneg_left hJM hl.le
      _ = _ := by ring
  have hTscale : T*X^2 ≤ 110000*C*P*L^2 := by
    calc
      _ = X^2*T := mul_comm _ _
      _ ≤ X^2*(10000*L*(C*X)*(A+D*J)) := mul_le_mul le_rfl hT ht (sq_nonneg _)
      _ = (10000*L*C)*(A*X^3+(D*J)*X^3) := by ring
      _ ≤ (10000*L*C)*(7*P*L+4*P*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (hpower (by decide : (3 : ℕ) ≤ 4)) ha0).trans hAscale)
          ((mul_le_mul_of_nonneg_left (hpower (by decide : (3 : ℕ) ≤ 8))
            (mul_nonneg hd0 hj)).trans hBscale)
      _ = _ := by ring
  have hXL : X^2 ≤ L := (hpower (by decide : (2 : ℕ) ≤ 8)).trans hL
  have hPL : P*L*X^2 ≤ P*L^2 := by
    calc
      _ ≤ P*L*L := mul_le_mul_of_nonneg_left hXL (by positivity)
      _ = _ := by ring
  have hLL : L^2*X^2 ≤ P*L^2 := by
    rw [mul_comm (L^2)]
    exact mul_le_mul_of_nonneg_right (hXL.trans (hlm.trans hmp)) (sq_nonneg _)
  have hJL : J*L^2*X^2 ≤ 4*P*L^2 := by
    calc
      _ = (J*X^2)*L^2 := by ring
      _ ≤ (J*M)*L^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hXL.trans hlm) hj) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hJM (sq_nonneg _)
  have hmain : (S*X)^2 ≤ (((5000000*C)*M*L*Z)*X)^2 := by
    calc
      _ = S^2*X^2 := by ring
      _ ≤ 32*M^2*(P*L+L^2+(T+J*L^2))*X^2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
      _ = 32*M^2*(P*L*X^2+L^2*X^2+(T*X^2+J*L^2*X^2)) := by ring
      _ ≤ 32*M^2*(P*L^2+P*L^2+(110000*C*P*L^2+4*P*L^2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hPL hLL) (add_le_add hTscale hJL))
          (by positivity)
      _ = (32*(6+110000*C))*(M^2*L^2*P) := by ring
      _ ≤ (5000000*C)^2*(M^2*L^2*P) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [mul_nonneg hc0 (sub_nonneg.mpr hc), hc]
      _ = _ := by rw [← hZ]; ring
  have htarget : 0 ≤ ((5000000*C)*M*L*Z)*X :=
    mul_nonneg (mul_nonneg (by positivity) hz.le) hx0.le
  exact le_of_mul_le_mul_right
    ((pow_le_pow_iff_left₀ (mul_nonneg hs hx0.le) htarget (by decide : (2 : ℕ) ≠ 0)).mp hmain)
    hx0

end KloostermanMoment

open Finset KloostermanProof KloostermanWindow
open scoped Pointwise
namespace KloostermanMoment

variable {p : ℕ} [NeZero p] [Fact p.Prime]

private theorem slice_support (p M : ℕ) [NeZero p] (hm : 0<M) (hmp : M<p) :
    let U := fourStepWindow p (smoothingLength p M)
    (((U-U).erase 0).card:ℝ) ≤ 4*((p:ℝ)/M) := by
  let U := fourStepWindow p (smoothingLength p M)
  have h : (((U-U).erase 0).card:ℝ) ≤ 2*(smoothingLength p M:ℝ) := by
    exact_mod_cast (card_le_card (erase_subset 0 (U-U))).trans
      (fourStepWindow_diff_card_le p (smoothingLength p M))
  have h' := smoothingLength_le_two_div p M hm hmp.le
  exact h.trans (by linarith only [h'])

set_option maxHeartbeats 850000 in
theorem slice_block (a : ZMod p) (ha : a≠0) (M k L : ℕ) (I : Finset ℕ) (α β : ℕ → ℂ)
    (hk : 0<k) (hl : 0<L) (hkm : k≤M) (hlm : L≤M) (hmp : M<p)
    (hkk : k^2<p) (hw : 2*k*L+1<p) (hkL : k≤L^2) (hlp : L^2≤p)
    (hi : ∀ i∈I, i∈Icc 1 k ∧ k ≤ i+L) (hc : I.card≤L)
    (hα : ∀ m∈Icc 1 M, ‖α m‖≤1) (hβ : ∀ i∈I, ‖β i‖≤1)
    (C X Z : ℝ) (hc' : 1≤C) (hx : 1≤X) (hz : 0<Z)
    (hZ : Z^2*X^2=p) (hL : X^8≤L) (hA : (L:ℝ)*X^8≤2*M)
    (hB : (p:ℝ)^((3:ℝ)/4)*X^8≤(M:ℝ)*L) (hD : (intervalDivisorCap (p^2):ℝ) ≤ C*X) :
    ‖∑ n∈I, ∑ m∈Icc 1 M, α m*β n*KloostermanWindow.kernel (a*(m:ZMod p)*(n:ZMod p)) 1‖ ≤
      (5000000*C)*M*L*Z := by
  let U := fourStepWindow p (smoothingLength p M)
  let J := (U-U).erase 0
  let F := sliceRows a I β
  have hm : 0<M := hk.trans_le hkm
  have hkp := hkm.trans_lt hmp
  have hsub : I ⊆ Icc 1 k := fun i h => (hi i h).1
  have hii (i : ℕ) (h : i∈I) : i<p := (mem_Icc.mp (hsub h)).2.trans_lt hkp
  have hin (i : ℕ) (h : i∈I) : (i:ZMod p) ≠ 0 := by
    intro he
    have hh := ZMod.val_natCast_of_lt (hii i h)
    rw [he, ZMod.val_zero] at hh
    have := (mem_Icc.mp (hsub h)).1
    omega
  have hj (h : ZMod p) (hh : h∈J) : h≠0 := (mem_erase.mp hh).1
  have ho : ‖wedgeTrace F 0‖ ≤ (p:ℝ)*L+L^2 :=
    (slice_origin a ha I β hii hβ).trans (by gcongr)
  have he (h : ZMod p) (hh : h∈J) :
      ‖wedgeTrace F h‖ ≤ ‖sliceMixed I β (-a/h)‖ + (L:ℝ)^2 :=
    (slice_nonzero a h ha (hj h hh) I β hin hβ).trans (by gcongr)
  have hT := slice_reindex a ha J hj I β hβ k L hk hl hkk hw hkL hlp hi hc
    (C*X) (one_le_mul_of_one_le_of_one_le hc' hx) hD
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  refine slice_scalar p M L J.card C X Z _ _ hp1 (by exact_mod_cast hl)
    (by exact_mod_cast hm) (by exact_mod_cast hlm) (by exact_mod_cast hmp.le)
    (Nat.cast_nonneg _) hc' hx hz (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
    hZ hL hA hB (slice_support p M hm hmp) hT ?_
  refine (slice_cut a M k I α β ha hm hmp hkp hsub hα).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add ho ?_) (by positivity)
  refine (sum_le_sum he).trans_eq ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]

end KloostermanMoment

open Finset KloostermanProof KloostermanWindow
namespace KloostermanMoment

set_option maxHeartbeats 1000000 in
theorem slice_boxes {p : ℕ} [NeZero p] [Fact p.Prime]
    (a : ZMod p) (ha : a≠0) (M N : ℕ) (hnm : N≤M) (hmp : M<p) (hnp : N^2<p)
    (α β : ℕ → ℂ) (hα : ∀ m∈Icc 1 M, ‖α m‖≤1) (hβ : ∀ n∈Icc 1 N, ‖β n‖≤1)
    (C X Z : ℝ) (hc : 1≤C) (hx : 1≤X) (hz : 0<Z)
    (hZ : Z^2*X^2=p) (hxx : 16≤X^8) (hn : X^16≤N)
    (hprod : (p:ℝ)^((3:ℝ)/4)*X^16≤(M:ℝ)*N) (hD : (intervalDivisorCap (p^2):ℝ) ≤ C*X) :
    ‖rawSum a M N α β‖ ≤ (10000000*C)*M*N*Z := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hcp : 0<C := zero_lt_one.trans_le hc
  obtain ⟨L,hl,hln,hnl,hw,hL,hA,hB,hcount⟩ :=
    slice_sizes p M N X hp hx hxx hn hnm hnp hprod
  have hN : 0<N := hl.trans_le hln
  have hA' : (L:ℝ)*X^8 ≤ 2*M := hA.trans (by gcongr)
  have hlp : L^2 ≤ p := (Nat.pow_le_pow_left hln 2).trans hnp.le
  let g (n : ℕ) := ∑ m∈Icc 1 M, α m * β n * KloostermanWindow.kernel (a*(m:ZMod p)*(n:ZMod p)) 1
  have hh (j : ℕ) (_ : j ∈ range (N/L+1)) :
      ‖∑ i∈Icc (j*L+1) (min ((j+1)*L) N), g i‖ ≤ (5000000*C)*M*L*Z := by
    let k := min ((j+1)*L) N
    let I := Icc (j*L+1) k
    have hk : 0<k := lt_min (Nat.mul_pos (Nat.succ_pos _) hl) hN
    have hkn : k≤N := min_le_right _ _
    have hk' : k≤j*L+L := by simpa only [add_mul, one_mul] using
      (show k ≤ (j+1)*L from min_le_left _ _)
    have hh' (i : ℕ) (h : i∈I) : i∈Icc 1 k ∧ k ≤ i+L := by
      obtain ⟨h1,h2⟩ := mem_Icc.mp h
      exact ⟨mem_Icc.mpr ⟨by omega, h2⟩, by omega⟩
    have hcard : I.card ≤ L := by unfold I; rw [Nat.card_Icc]; omega
    have hb (i : ℕ) (h : i∈I) : ‖β i‖≤1 :=
      hβ i (Icc_subset_Icc_right hkn (hh' i h).1)
    have hkk := (Nat.pow_le_pow_left hkn 2).trans_lt hnp
    have hw' : 2*k*L+1 < p := lt_of_le_of_lt (by gcongr) hw
    exact slice_block a ha M k L I α β hk hl (hkn.trans hnm) (hln.trans hnm) hmp
      hkk hw' (hkn.trans hnl) hlp hh' hcard hα hb C X Z hc hx hz hZ hL hA' hB hD
  unfold rawSum
  rw [sum_comm]
  refine (slice_blocks N L hl g).trans ((sum_le_sum hh).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_range]
  have hc' : (↑(N/L+1 : ℕ):ℝ)*L ≤ 2*N := by exact_mod_cast hcount
  calc
    _ = ((5000000*C)*M*Z)*((↑(N/L+1 : ℕ):ℝ)*L) := by ring
    _ ≤ ((5000000*C)*M*Z)*(2*N) := by gcongr
    _ = _ := by ring

end KloostermanMoment

open Finset KloostermanProof KloostermanWindow
namespace KloostermanMoment

private theorem slice_cap (δ : ℝ) (hδ : 0<δ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ p : ℕ, 0<p →
      (intervalDivisorCap (p^2):ℝ) ≤ D * (p:ℝ)^(δ/16) := by
  obtain ⟨C,hc,h⟩ := intervalDivisorCap_le_rpow (δ/32) (by positivity)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro p hp
  have he : (↑(p^2:ℕ):ℝ)^(δ/32) = (p:ℝ)^(δ/16) := by
    rw [Nat.cast_pow, ←Real.rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  refine (h (p^2)).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem slice_uniform (δ : ℝ) (hδ : 0<δ) (hhi : δ≤1/4) :
    ∃ C : ℝ, 0<C ∧ ∀ (p : ℕ) [NeZero p] [Fact p.Prime] (a : ZMod p) (M N : ℕ)
      (α β : ℕ → ℂ), a≠0 → (p:ℝ)^(1/4+δ)≤M → (p:ℝ)^(1/4+δ)≤N → M≤p → N≤p →
      (p:ℝ)^(3/4+δ)≤(M:ℝ)*N → (∀ m∈Icc 1 M, ‖α m‖≤1) → (∀ n∈Icc 1 N, ‖β n‖≤1) →
      ‖rawSum a M N α β‖ ≤ C*M*N*(p:ℝ)^(1/2-δ/16) := by
  obtain ⟨D,hD,hcap⟩ := slice_cap δ hδ
  obtain ⟨E,hE,H⟩ := raw_uniform_sharp_delta (1/4) (by norm_num) le_rfl
  let A := (16:ℝ)^(2/δ)
  let C := max (10000000*D) (max A E)
  have hd : 10000000*D≤C := le_max_left _ _
  have he : E≤C := (le_max_right _ _).trans (le_max_right _ _)
  have ha' : A≤C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : 2≤C := by linarith only [hd,hD]
  have hc : 0<C := hE.trans_le he
  refine ⟨C,hc,?_⟩
  intro p _ _ a M N α β ha hMs hNs hMp hNp hMN hα hβ
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hp : (0:ℝ)<p := by positivity
  let X := (p:ℝ)^(δ/16)
  let Z := (p:ℝ)^(1/2-δ/16)
  have hx : 1≤X := Real.one_le_rpow hp1 (by positivity)
  have hz : 1≤Z := Real.one_le_rpow hp1 (by linarith only [hhi])
  have hxx : X^8 = (p:ℝ)^(δ/2) := by
    unfold X
    rw [←Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  by_cases hlarge : 16≤X^8
  case neg =>
    have hpc : (p:ℝ) ≤ C := by
      by_contra! h
      have ht : A^(δ/2) ≤ (p:ℝ)^(δ/2) :=
        Real.rpow_le_rpow (by unfold A; positivity) (ha'.trans h.le) (by positivity)
      apply hlarge
      rw [hxx]
      rwa [show A^(δ/2)=(16:ℝ) by
        unfold A
        rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤16), show 2/δ*(δ/2)=1 by field_simp,
          Real.rpow_one]] at ht
    calc
      _ ≤ ((M:ℝ)*N)*p := raw_bound a M N α β hα hβ
      _ = (p:ℝ)*M*N*1 := by ring
      _ ≤ C*M*N*Z := by gcongr
  have hx16 : X^16 = (p:ℝ)^δ := by
    unfold X
    rw [←Real.rpow_mul_natCast hp.le]
    congr 1
    push_cast
    ring
  have hZ : Z^2*X^2 = p := by
    unfold Z X
    rw [←Real.rpow_mul_natCast hp.le, ←Real.rpow_mul_natCast hp.le, ←Real.rpow_add hp]
    push_cast
    rw [show (1/2-δ/16)*2+δ/16*2=1 by ring, Real.rpow_one]
  have ordered (m n : ℕ) (hm : m ≤ p) (hn : n ≤ p) (hnm : n ≤ m)
      (hns : (p:ℝ)^(1/4+δ) ≤ n) (hprod : (p:ℝ)^(3/4+δ) ≤ (m:ℝ)*n)
      (w z : ℕ → ℂ) (hw : ∀ i∈Icc 1 m, ‖w i‖≤1) (hz' : ∀ j∈Icc 1 n, ‖z j‖≤1) :
      ‖rawSum a m n w z‖ ≤ C*m*n*Z := by
    have hn1 : 1 ≤ n := by
      exact_mod_cast (Real.one_le_rpow hp1 (by linarith : (0:ℝ)≤1/4+δ)).trans hns
    by_cases hfull : m=p
    · subst m
      have hs : (p:ℝ)^(δ/4) ≤ n := (Real.rpow_le_rpow_of_exponent_le hp1
        (by linarith only [hδ] : δ/4 ≤ 1/4+δ)).trans hns
      have h := cubic_full_row a ha n hn1 hn w z hw hz' _ hs
      rw [show 1/2-δ/4/4=1/2-δ/16 by ring] at h
      unfold Z
      exact h.trans (by gcongr)
    have hmp : m<p := lt_of_le_of_ne hm hfull
    by_cases hnp : n^2<p
    · have hX : X^16 ≤ n := by
        rw [hx16]
        exact (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : δ ≤ 1/4+δ)).trans hns
      have hP : (p:ℝ)^((3:ℝ)/4)*X^16 ≤ (m:ℝ)*n := by
        rwa [hx16, ←Real.rpow_add hp]
      exact (slice_boxes a ha m n hnm hmp hnp w z hw hz' D X Z hD hx (zero_lt_one.trans_le hz)
        hZ hlarge hX hP (hcap p (NeZero.pos p))).trans (by gcongr)
    have hn2 : (p:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast le_of_not_gt hnp
    have hn' : (p:ℝ)^(1/4+1/4:ℝ) ≤ n := by
      rw [show (1/4+1/4:ℝ)=1/2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (Real.sqrt_le_iff.mpr ⟨by positivity,hn2⟩)
    have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
    have hp' : (p:ℝ)^(3/4+1/4:ℝ) ≤ (m:ℝ)*n := by
      rw [show (3/4+1/4:ℝ)=1 by norm_num, Real.rpow_one]
      exact hn2.trans (by rw [sq]; gcongr)
    have hsave : (p:ℝ)^(1/2-(1/4-11/60)/4:ℝ) ≤ Z :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith only [hhi])
    exact (H p a m n w z ha (hn'.trans hnm') hn' hm hn hp' hw hz').trans (by gcongr)
  rcases le_total N M with ho|ho
  · exact ordered M N hMp hNp ho hNs hMN α β hα hβ
  · rw [rawSum_exchange]
    have hprod : (p:ℝ)^(3/4+δ) ≤ (N:ℝ)*M := by rwa [mul_comm (N:ℝ) M]
    simpa only [mul_right_comm C (N:ℝ) (M:ℝ)] using ordered N M hNp hMp ho hMs hprod β α hβ hα

end KloostermanMoment

end
