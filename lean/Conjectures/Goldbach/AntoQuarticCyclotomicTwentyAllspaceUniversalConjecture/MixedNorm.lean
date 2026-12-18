import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.HitPiece
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.BrunPiece
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Tighten
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Envelope

/-!
# The second moment of a screened Selberg increment

The Selberg increment has unit coefficients on an interval of conductors.
On points avoiding all small primes, the truncated expansion of the screen
is uniformly close to one. This gives an upper bound for the second moment
using the same box as the original lattice estimate.

Based on the adaptations of @zhengjieji's seventh cyclotomic proof
(108bb05fa) and MaynardIdealAnalytic.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
-/

open NumberField CMGold Seven Finset Filter Real
open scoped Classical BigOperators

namespace Twenty
noncomputable section

variable {J A : Finset (Ideal O)} {D E M k : ℕ} {L : ℝ}

private lemma screened_piece_sq {S : Finset (Finset (Ideal O))}
    (hp : ∀ P ∈ J, Prime P) (hdis : Disjoint J A) (hs : S ⊆ A.powerset)
    (hL : 0 < L) (hsum : (∑ P ∈ J, 1/(P.absNorm:ℝ)) ≤ 2*log L)
    (hk : ((2:ℝ)^k)⁻¹ * L^8 ≤ 1/8) (b : Finset (Ideal O) → ℝ) (x : O) :
    ((if ∀ P ∈ J, x ∉ P then (1:ℝ) else 0) *
      selPiece S b (A.filter fun P => x ∈ P))^2 ≤
      4/3 * (selPiece (brunSupport J k S) (brunCoeff J A b)
        ((J ∪ A).filter fun P => x ∈ P))^2 := by
  rw [brunPiece_mul hdis hs, mul_pow, mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hx : ∀ P ∈ J, x ∉ P
  · have h₀ : J.filter (fun P => x ∈ P) = ∅ := filter_eq_empty_iff.mpr hx
    have h₁ : selEnvelope J (J.filter fun P => x ∈ P) ≤ L^4 := by
      refine le_trans (le_of_eq ?_) (selDensity_inv_pow hp hL hsum)
      rw [h₀,selEnvelope,primeDensity,← prod_inv_distrib]
      refine prod_congr rfl fun P hP => ?_
      rw [selAtom,ite_eq_right (notMem_empty _),abs_of_pos (selCost_pos (hp P hP))]
      symm
      apply inv_eq_of_mul_eq_one_right
      rw [mul_add,mul_one,selCost_cancel (hp P hP)]
      ring
    have h₂ := (brun_tail hp k x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (selEnvelope_ge_one _ _)) h₁ 2)
      (by positivity : (0:ℝ) ≤ ((2:ℝ)^k)⁻¹))
    rw [← pow_mul] at h₂
    have h₂ := h₂.trans hk
    rw [ite_eq_left hx] at h₂ ⊢
    have aux (a : ℝ) (h : |1-a| ≤ 1/8) : (1:ℝ)^2 ≤ 4/3 * a^2 := by
      have : 7/8 ≤ a := by linarith [(abs_le.mp h).2]
      linarith [pow_le_pow_left₀ (by norm_num) this 2]
    exact aux _ h₂
  · rw [ite_eq_right hx,zero_pow (by decide)]
    positivity

private lemma selPack_upper_subset {M E R I : ℕ} (hI : I ≤ R) :
    selPack (selUpper M E) I ⊆ selPack (selUpper M R) I := by
  intro s hs
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp h₀
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h₁⟩
  intro P hP
  obtain ⟨hp,hm,_⟩ := selUpper_mem.mp (hsub hP)
  refine selUpper_mem.mpr ⟨hp,hm,?_⟩
  exact (single_le_prod (f:=Ideal.absNorm) (fun Q hQ => show 1 ≤ Q.absNorm from
    absNorm_pos (selUpper_prime M E Q (hsub hQ)).ne_zero) hP).trans (h₁.trans hI)

theorem selWeight_upper {M E R I : ℕ} (hE : I ≤ E) (hR : I ≤ R) (x : O) :
    selWeight (selUpper M E) I ((selUpper M E).filter fun P => x ∈ P) =
    selWeight (selUpper M R) I ((selUpper M R).filter fun P => x ∈ P) := by
  have he : selPack (selUpper M E) I = selPack (selUpper M R) I :=
    Subset.antisymm (selPack_upper_subset hR) (selPack_upper_subset hE)
  rw [selWeight,selWeight,selG,selG,he]
  refine congrArg (· / _) (sum_congr rfl fun s hs => ?_)
  have hs' : s ∈ selPack (selUpper M E) I := he.symm ▸ hs
  refine prod_congr rfl fun P hP => ?_
  have h₀ := mem_powerset.mp (mem_filter.mp hs).1 hP
  have h₁ := mem_powerset.mp (mem_filter.mp hs').1 hP
  simp [selAtom,h₀,h₁]

namespace ConeSelection
open Twenty.WedgeGrid

variable {m T h l d r n : ℕ} {z : O} {ε δ c C : ℝ} {U : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h U)

theorem selWeight_upper_cell {M E R I : ℕ} (hE : I ≤ E) (hR : I ≤ R)
    (hn : h + 4*d < n) (j : Fin 4) {x : O} (hx : x ∈ q.cell) :
    selWeight (selUpper M E) I ((selUpper M E).filter fun P =>
      x + shiftedPosition z q.b₀ j ∈ P) =
    selWeight (selUpper M R) I (q.selLarge n d (selUpper M R) j (gridMap n x)) := by
  have hx' : x ∈ slideCell h (d + d) q.n :=
    slideCell_mem.mpr fun i => by have := coneCell_mem.mp hx i; omega
  rw [q.selLarge_val hn _ _ hx']
  exact selWeight_upper hE hR _

lemma cell_sample_le (hd : 0 < d) (hl : 0 < l) (f : O → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ q.cell.filter (· ∈ q.lattice), f x) ≤
      q.selPrice d l r * ∑ y ∈ q.selSamples d l r, q.selPay d y * f (selPoint y) := by
  let n := h+2*d+1
  let s := (slideCell h d q.n).filter (· ∈ q.lattice)
  have hn : h + 2*d < n := Nat.lt_succ_self _
  have hs : q.cell.filter (· ∈ q.lattice) ⊆ s := by
    apply filter_subset_filter
    intro x hx
    exact slideCell_mem.mpr fun i => by have := coneCell_mem.mp hx i; omega
  let g := Function.invFunOn (gridMap n) (↑s : Set O)
  have he (x : O) (hx : x ∈ s) : g (gridMap n x) = x := by
    refine Set.InjOn.leftInvOn_invFunOn (s := (↑s : Set O)) (f := gridMap n) ?_ hx
    intro x hx y hy
    exact slideCell_inj q.n hn (mem_filter.mp hx).1 (mem_filter.mp hy).1
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hf x)) ?_
  have hdom := q.sel_dom (r:=r) g selPoint (fun x _ hx hx' => he _ (mem_filter.mpr ⟨hx,hx'⟩))
    hn hl hd f hf
  refine le_trans (le_of_eq ?_) hdom
  change _ = ∑ x ∈ s.image (gridMap n), f (g x)
  rw [sum_image]
  · exact sum_congr rfl fun x hx => by rw [he x hx]
  intro x hx y hy hxy
  exact (he x hx).symm.trans ((congrArg g hxy).trans (he y hy))

set_option maxHeartbeats 800000 in
private lemma sample_piece_sq {S : Finset (Finset (Ideal O))}
    {b : Finset (Ideal O) → ℝ} {N H : ℕ} {η : ℝ} (v : O)
    (hp : ∀ P ∈ A, Prime P) (hS : S ⊆ selPack A H)
    (hb : ∀ s ∈ S, |b s| ≤ (1:ℝ)*8^s.card)
    (hL : 0 < L) (hsum : (∑ P ∈ A, 1/(P.absNorm:ℝ)) ≤ 2*log L)
    (hdis : Disjoint A q.selFixed) (hd : 0 < d) (hl : 0 < l)
    (hgeo : geoConst K * N ≤ M)
    (hq : H*H * splitB q.D * q.lattice.index < N^8)
    (hη : (32*M / (l:ℝ))^r * (N:ℝ)^8 ≤ η) :
    (∑ y ∈ q.selSamples d l r, q.selPay d y *
      (selPiece S b (A.filter fun P => selPoint y + v ∈ P))^2) ≤
      (∑ e ∈ S, b e^2 * ∏ P ∈ e, selCost P) +
        (1*(L^4)^8)*(1*(L^4)^8)*η*exp (2048^2 * ∑ P ∈ A, 1/(P.absNorm:ℝ)) := by
  let _ : ∀ P : A, Finite (O ⧸ P.val) := fun P => (Ideal.absNorm_ne_zero_iff P.val).mp
    (absNorm_pos (hp P.val P.property).ne_zero).ne'
  let _ : ∀ P : A, Fintype (O ⧸ P.val) := fun P => Fintype.ofFinite _
  have hcrt := q.selPiece_CRT v v hp hS hb zero_le_one
    (selDensity_inv_pow hp hL hsum) hdis hd hl hgeo hq hη
  rw [selPiece_shift_cov hp (hS.trans (filter_subset _ _)),sub_self] at hcrt
  simp only [shiftFactor_zero,mul_one] at hcrt
  simpa only [sq,add_comm] using sub_le_iff_le_add.mp (abs_le.mp hcrt).2

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem screened_increment_sq {B N : ℕ} {η : ℝ} (v : O)
    (hp : ∀ P ∈ J ∪ A, Prime P) (hdis : Disjoint J A)
    (hm : ∀ P ∈ J, P.absNorm ≤ M) (hM : 1 ≤ M) (hD : 1 ≤ D) (hDE : D ≤ E)
    (hL : 0 < L) (hsum : (∑ P ∈ J ∪ A, 1/(P.absNorm:ℝ)) ≤ 2*log L)
    (hk : ((2:ℝ)^k)⁻¹ * L^8 ≤ 1/8)
    (hfix : Disjoint (J ∪ A) q.selFixed) (hd : 0 < d) (hl : 0 < l)
    (hgeo : geoConst K * N ≤ B)
    (hq : M^k*E * (M^k*E) * splitB q.D * q.lattice.index < N^8)
    (hη : (32*B / (l:ℝ))^r * (N:ℝ)^8 ≤ η)
    (herr : (1*(L^4)^8)*(1*(L^4)^8)*η*exp (2048^2 * ∑ P ∈ J ∪ A, 1/(P.absNorm:ℝ)) ≤
      (primeDensity J * (selG A E - selG A D))/2) :
    (∑ x ∈ q.cell.filter (· ∈ q.lattice),
      ((if ∀ P ∈ J, x + v ∉ P then (1:ℝ) else 0) *
        selIncrement A D E (A.filter fun P => x + v ∈ P))^2) ≤
      2 * q.selPrice d l r * primeDensity J * (selG A E - selG A D) := by
  let S := selPack A E \ selPack A D
  let b : Finset (Ideal O) → ℝ := fun _ => 1
  have hJ : ∀ P ∈ J, Prime P := fun P hP => hp P (mem_union_left _ hP)
  have hA : ∀ P ∈ A, Prime P := fun P hP => hp P (mem_union_right _ hP)
  have hJ' : (∑ P ∈ J, 1/(P.absNorm:ℝ)) ≤ 2*log L :=
    (sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => by positivity)).trans hsum
  have hS : S ⊆ A.powerset := sdiff_subset.trans (filter_subset _ _)
  have hb (e : Finset (Ideal O)) (_ : e ∈ S) : |b e| ≤ (1:ℝ)*8^e.card := by
    rw [show b e = 1 from rfl,abs_one,one_mul]
    exact one_le_pow₀ (by norm_num)
  have hbr := brun_diagonal hJ hA hdis hS k b
  have he : (∑ e ∈ S, b e^2 * ∏ P ∈ e, selCost P) = selG A E - selG A D := by
    simp only [S,b,one_pow,one_mul,selG,sum_sdiff_eq_sub (selPack_mono A hDE)]
  rw [he] at hbr
  have hb' := q.sample_piece_sq v hp
    (brunSupport_pack hdis (show S ⊆ selPack A E from sdiff_subset) hm hM k)
    (brunCoeff_bound hJ hdis hS hb k) hL hsum hfix hd hl hgeo hq hη
  have hI (B : Finset (Ideal O)) : selIncrement A D E B = selPiece S b B := by
    simp only [selIncrement_basis hA hD hDE,selPiece,S,b,one_mul]
  simp_rw [hI]
  refine le_trans (sum_le_sum fun x _ => screened_piece_sq hJ hdis hS hL hJ' hk b (x+v)) ?_
  rw [← mul_sum]
  have hpos := q.selPrice_pos (l:=l) (r:=r) hd
  refine le_trans (mul_le_mul_of_nonneg_left (q.cell_sample_le (r:=r) hd hl
    (fun x => selPiece (brunSupport J k S) (brunCoeff J A b)
      ((J ∪ A).filter fun P => x+v ∈ P) ^ 2) (fun _ => sq_nonneg _)) (by norm_num)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hb'.trans (add_le_add hbr herr)) hpos.le) (by norm_num)) ?_
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem cell_mixed_fourth {t : ℝ} {I : ℕ} (J : Finset (Ideal O)) (j : Fin 4)
    (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (h : D ≤ E) (hI : 1 ≤ I)
    (hcrt : q.BoxCRT A d l r) (hd : 0 < d) (hl : 0 < l)
    (ht : 1 ≤ t) (hL : 2 ≤ L) (hLt : L ≤ t^101)
    (hsum : ∑ P ∈ A, 1/(P.absNorm:ℝ) ≤ 2*log L)
    (hT : 0 < T) (hc : 0 < c) (hC : 0 < C) (hs : (C*8)^8 ≤ (T:ℝ)^2) :
    (∑ x ∈ q.cell.filter (· ∈ q.lattice),
      ((if ∀ P ∈ J, x + shiftedPosition z q.b₀ j ∉ P then (1:ℝ) else 0) *
        selMixed A D E I (A.filter fun P => x + shiftedPosition z q.b₀ j ∈ P))^4) ≤
      q.selPrice d l r * t^(2^90:ℕ) := by
  refine le_trans (sum_le_sum ?_) ((q.cell_envelope hp hcrt hd hl 8 j hL hsum hT hc hC hs).trans ?_)
  · intro x _
    let B := A.filter fun P => x + shiftedPosition z q.b₀ j ∈ P
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (selMixed_abs hp hD h hI B) 4
    rw [Even.pow_abs (by decide : Even 4), ← pow_mul] at h₁
    split
    · rw [one_mul]
      exact h₁
    · rw [zero_mul, zero_pow (by decide)]
      exact Even.pow_nonneg (by decide : Even 8) _
  apply mul_le_mul_of_nonneg_left _ (q.selPrice_pos hd).le
  refine (pow_le_pow_left₀ (by linarith only [hL]) hLt _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ ht (by unfold BoxMoment.fee; decide)

end ConeSelection

namespace WedgeGrid

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private lemma increment_tails :
    ∀ᶠ t : ℝ in atTop, ((2:ℝ)^⌊t⌋₊)⁻¹ * (selLog t)^8 ≤ 1/8 ∧
      ∀ a : ℝ, a ≤ 2*log (selLog t) →
        (1*((selLog t)^4)^8)*(1*((selLog t)^4)^8)*exp (-t^100)*exp (2048^2*a) ≤
          (t^101)⁻¹/2 := by
  filter_upwards [eventually_ge_atTop (1000000000000:ℝ),selLog_bounds,
    tails (1+101*8)] with t ht hl hk
  have ht' : 1 ≤ t := by linarith
  have ht₀ : 0 < t := by linarith
  have hL : 0 < selLog t := (show 0 < 8*t^100 by positivity).trans_le hl.1
  constructor
  · have h₀ : ((2:ℝ)^⌊t⌋₊)⁻¹ ≤ 2/t^(1+101*8) := by
      rw [← one_div]; exact (le_add_of_nonneg_left (exp_pos _).le).trans hk
    refine (mul_le_mul h₀ (pow_le_pow_left₀ hL.le hl.2.2 8) (by positivity) (by positivity)).trans ?_
    rw [← pow_mul,pow_add,← div_div,div_mul_cancel₀ _ (by positivity),pow_one]
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith only [ht])
  intro a ha
  have hlog := (log_le_log hL hl.2.2).trans_eq (log_pow _ _)
  have htlog := log_le_sub_one_of_pos ht₀
  have ht2 := pow_le_pow_right₀ ht' (by decide : 2 ≤ 100)
  have ht3 := mul_le_mul_of_nonneg_left ht ht₀.le
  have htwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by norm_num),
    log_inv,log_pow,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_exp,one_mul,log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast at hlog ⊢
  linarith only [ha, hlog, htlog, ht2, ht3, htwo, ht]

namespace Margin
open Twenty.ConeSelection

variable (r : Margin)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private lemma increment_crt (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {m h z ε δ c C S} (q : ConeSelection m z ε δ c C (scaleT t) h S)
      {M E : ℕ}, (M:ℝ) ≤ t^a → E ≤ (scaleT t)^3 →
      M^⌊t⌋₊*E * (M^⌊t⌋₊*E) * splitB q.D * q.lattice.index < (r.box t)^8 := by
  filter_upwards [r.powers a, r.shell_bound, scaleT_log, eventually_ge_atTop (1:ℝ),
    ((tendsto_pow_atTop (by decide : 100 ≠ 0)).const_mul_atTop r.pos).eventually
      (eventually_ge_atTop 100)] with t hpow hbudget hlog ht hu m h z ε δ c C S q M E hM hE
  change 100 ≤ r.u*t^100 at hu
  have hu' := mul_le_mul_of_nonneg_right r.small (by positivity : 0 ≤ t^100)
  have hf : exp ((1-3*r.u)*t^100) ≤ (r.box t:ℝ) := slide_floor (by linarith) (by linarith)
  have hT : (scaleT t:ℝ) ≤ exp (t^100) :=
    (log_le_iff_le_exp (Nat.cast_pos.mpr hlog.1)).mp hlog.2.2
  have h₁ : (M:ℝ)^⌊t⌋₊ * E ≤ exp (r.u*t^100) * exp (t^100)^3 :=
    mul_le_mul ((pow_le_pow_left₀ (by positivity) hM _).trans hpow)
      ((Nat.cast_le (α:=ℝ) |>.mpr hE).trans (by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hT _))
      (by positivity) (by positivity)
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  rw [mul_assoc _ (splitB q.D:ℝ)]
  refine lt_of_le_of_lt
    (mul_le_mul (mul_le_mul h₁ h₁ (by positivity) (by positivity))
      ((fixed_level q).trans hbudget) (by positivity) (by positivity)) ?_
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le hf 8)
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_nat_mul,exp_lt_exp]
  push_cast
  linarith only [hu,hu']

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem increment_cell (a : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∀ {m h z ε δ c C S} (q : ConeSelection m z ε δ c C (scaleT t) h S)
      {M D E : ℕ} {A : Finset (Ideal O)} (v : O),
      1 ≤ M → (M:ℝ) ≤ t^a → 1 ≤ D → D ≤ E → E ≤ (scaleT t)^3 →
      (∀ P ∈ A, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t)) →
      Disjoint (q.selSmall M) A → Disjoint A q.selFixed →
      (t^101)⁻¹ ≤ primeDensity (q.selSmall M) * (selG A E - selG A D) →
      (∑ x ∈ q.cell.filter (· ∈ q.lattice),
        ((if ∀ P ∈ q.selSmall M, x + v ∉ P then (1:ℝ) else 0) *
          selIncrement A D E (A.filter fun P => x + v ∈ P))^2) ≤
        2 * q.selPrice (inner t) (r.drawSize t) r.count * primeDensity (q.selSmall M) *
          (selG A E - selG A D) := by
  filter_upwards [r.increment_crt a,r.cover_eventually,increment_tails,
    selLog_atTop.eventually prime_reciprocal_le,selLog_bounds,small_power a,
    eventually_ge_atTop (1:ℝ)] with t hcrt hcov herr hsum hl hp ht
      m h z ε δ c C S q M D E A v hM hM' hD hDE hE hA hdis hfix hmin
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hL : 0 < selLog t := (show 0 < 8*t^100 by positivity).trans_le hl.1
  have hpr : ∀ P ∈ q.selSmall M ∪ A, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t) := by
    intro P hP
    rcases mem_union.mp hP with h₀|h₀
    · obtain ⟨h₁,h₂⟩ := q.selSmall_mem h₀
      exact ⟨h₁, (Nat.cast_le.mpr h₂).trans (hM'.trans (hp.2.trans
        (exp_le_exp.mpr (by linarith only [hl.1,show 0 < t^100 by positivity]))))⟩
    exact hA P h₀
  have hp' : ∀ P ∈ q.selSmall M ∪ A, Prime P := fun P hP => (hpr P hP).1
  have hs := hsum _ hp' fun P hP => (hpr P hP).2
  have hf : Disjoint (q.selSmall M ∪ A) q.selFixed := disjoint_union_left.mpr
    ⟨disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 h₂,hfix⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hcov
  exact q.screened_increment_sq v hp' hdis (fun _ hP => (q.selSmall_mem hP).2)
    hM hD hDE hL hs herr.1 hf h₁ h₂ h₃ (hcrt q hM' hE) h₄
    ((herr.2 _ hs).trans (div_le_div_of_nonneg_right hmin (by norm_num)))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem mixed_box :
    ∀ᶠ t : ℝ in atTop, 0 < inner t ∧ 0 < r.drawSize t ∧
      ∀ {m h z ε δ c C S} (q : ConeSelection m z ε δ c C (scaleT t) h S)
        {A : Finset (Ideal O)}, (∀ P ∈ A, Prime P) → Disjoint A q.selFixed →
          q.BoxCRT A (inner t) (r.drawSize t) r.count := by
  filter_upwards [r.increment_crt 0,r.cover_eventually,scaleT_log] with t hcrt hcov hs
  obtain ⟨hd,hl,hgeo,hη⟩ := hcov
  refine ⟨hd,hl,?_⟩
  intro m h z ε δ c C S q A hp hdis s hs'
  obtain ⟨hs',hn⟩ := mem_filter.mp hs'
  have hsub := mem_powerset.mp hs'
  refine q.selCRT (fun P hP => hp P (hsub hP)) (hdis.mono_left hsub) hd hl hgeo ?_
    (hη.trans (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity))))
  have h := hcrt q (M:=1) (E:=scaleT t) (by simp) (Nat.le_self_pow (by decide) _)
  simp only [one_pow,one_mul] at h
  have h₁ : scaleT t ≤ scaleT t * scaleT t := le_mul_of_one_le_right (Nat.zero_le _) hs.1
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hn.trans h₁))) h

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
theorem mixed_fourth_cell {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, ∀ {m h z ε δ S} (q : ConeSelection m z ε δ c C (scaleT t) h S)
      {D E I : ℕ} {A : Finset (Ideal O)} (J : Finset (Ideal O)) (j : Fin 4),
      1 ≤ D → D ≤ E → 1 ≤ I →
      (∀ P ∈ A, Prime P ∧ (P.absNorm:ℝ) ≤ exp (selLog t)) → Disjoint A q.selFixed →
      (∑ x ∈ q.cell.filter (· ∈ q.lattice),
        ((if ∀ P ∈ J, x + shiftedPosition z q.b₀ j ∉ P then (1:ℝ) else 0) *
          selMixed A D E I (A.filter fun P => x + shiftedPosition z q.b₀ j ∈ P))^4) ≤
        q.selPrice (inner t) (r.drawSize t) r.count * t^(2^90:ℕ) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp scaleT_atTop
  filter_upwards [r.mixed_box,scaleT_log,eventually_ge_atTop (1:ℝ),
    selLog_atTop.eventually prime_reciprocal_le,selLog_bounds,
    selLog_atTop.eventually (eventually_ge_atTop 2),
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht).eventually
      (eventually_ge_atTop ((C*8)^8))]
    with t hbox hs ht' hprime hlog hL hsize m h z ε δ S q D E I A J j hD hDE hI hA hdis
  have hp (P) (hP : P ∈ A) := (hA P hP).1
  have hsum := hprime _ hp fun P hP => (hA P hP).2
  exact q.cell_mixed_fourth J j hp hD hDE hI (hbox.2.2 q hp hdis) hbox.1 hbox.2.1
    ht' hL hlog.2.2 hsum hs.1 hc hC hsize

end Margin
end WedgeGrid
end
end Twenty
