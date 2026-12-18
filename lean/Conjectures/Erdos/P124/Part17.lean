import Conjectures.Erdos.P124.Part16
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPHashNear
open Finset Filter Metric
open scoped Classical Topology
variable {r b B t n U R K : ℕ} {w : Fin b → ℝ} {a : epV r}

lemma epRPArray_bounded (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (a : epV r) :
    ∃ K : ℕ, b ≤ K ∧ (epRPArray hw r).Bounded K ∧
      ∀ q : epV r, dist (epDirMap q) (epDirMap a) ≤ 1 →
        ((epRPArray hw r).project (epDirMap q)).Bounded K := by
  let E := epRPArray hw r
  obtain ⟨c,hc,h⟩ := ep_finite_bound (fun z => max ‖E.v 0 z‖ |Real.log (E.w 0 z)|)
  have he : E.Bounded c :=
    ⟨fun _ z => (le_max_left _ _).trans (h z),fun _ z _ => (le_max_right _ _).trans (h z)⟩
  obtain ⟨K,hK⟩ := exists_nat_ge (max (b:ℝ) (max c ((1+‖epDirMap a‖)*c)))
  have hb : (b:ℝ) ≤ K := (le_max_left _ _).trans hK
  have hh : c ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans hK)
  refine ⟨K,by exact_mod_cast hb,⟨fun t z => (he.1 t z).trans hh,
    fun t z ht => (he.2 t z ht).trans hh⟩,?_⟩
  intro q hq
  have hp := (norm_le_norm_sub_add (epDirMap q) (epDirMap a)).trans
    (add_le_add_left (show ‖epDirMap q-epDirMap a‖ ≤ 1 by rwa [dist_eq_norm] at hq) _)
  exact E.project_bounded _ he hh ((mul_le_mul_of_nonneg_right hp (zero_le_one.trans hc)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hK)))

lemma epRPArray_near (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 1 < b) (hB : b ≤ B)
    (hm : (∑ z, w z)^r ≤ b) (hU : 0 < U) (ha : epBoxSep r B U a)
    {ρ : ℝ} (hr : ρ < 0) :
    ∀ᶠ q : epV r in 𝓝 a, ∃ K : ℕ, b ≤ K ∧ ∃ C : ℝ,
      ((epRPArray hw r).project (epDirMap q)).Rate b K ρ C := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨K,hK,he,hq⟩ := epRPArray_bounded hw a
  obtain ⟨σ,hs,hs'⟩ := exists_between hr
  obtain ⟨C,hC,h⟩ := epRPArray_rate hw hb hB hm hU ha (by omega : 1 ≤ K)
    (hq a (by simp)) hs'
  obtain ⟨n,hn⟩ := ep_choose_ceil (sub_pos.mpr hs) C
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.cast_zero,mul_zero] at hn; linarith)
  have hg : Tendsto epDirMap (𝓝 a) (𝓝 (epDirMap a)) := (epDirs r).continuous.continuousAt (x:=a)
  filter_upwards [hg.eventually (ball_mem_nhds _ (by positivity :
    (0:ℝ) < min 1 ((b:ℝ)^n)⁻¹))] with q hq'
  have ht := lt_min_iff.mp hq'
  refine ⟨K,hK,_,epDig.rate_block _ (hq q ht.1.le) hb hn' ?_⟩
  intro t
  have hd := ht.2
  rw [dist_comm,dist_eq_norm] at hd
  exact ((epRPArray hw r).project_cap_near he hb (h t n) hd.le).mono le_rfl (by linarith)

end EPHashNear

section EPHashCongr
open Finset Filter Metric
open scoped Classical Topology
variable {r b B t n M D : ℕ} {a : epV r}

noncomputable def epRPDilate (c : Fin r → ℕ) (D : ℕ) : epV r :=
  fun i => (c i:ℝ) / D

noncomputable def epRPRound (M D : ℕ) (v : Fin r → ℕ) (a : epV r) (i : Fin r) : ℕ :=
  (v i % M) + M * (⌊D * a i⌋₊+1)

lemma epRPRound_mod (hM : 0 < M) (D : ℕ) (v : Fin r → ℕ) (a : epV r) (i : Fin r) :
    0 < epRPRound M D v a i ∧ epRPRound M D v a i % M = v i % M := by
  unfold epRPRound
  exact ⟨by positivity,by rw [Nat.add_mul_mod_self_left,Nat.mod_mod]⟩

lemma epRPRound_near (hM : 0 < M) (hD : 0 < D) (v : Fin r → ℕ) (ha : ∀ i, 0 ≤ a i) :
    dist (epRPDilate (epRPRound M D v a) (M*D)) a ≤ (2:ℝ)/D := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,epRPDilate,epRPRound]
  have hl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (ha i))
  have hu := Nat.lt_floor_add_one (D*a i)
  have hv : ((v i % M:ℕ):ℝ) ≤ M := by exact_mod_cast (Nat.mod_lt (v i) hM).le
  have hp := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) M)
  have hq := mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α:=ℝ) M)
  push_cast
  rw [abs_le]
  constructor
  · field_simp
    linarith only [hq,Nat.cast_nonneg (α:=ℝ) (v i % M),Nat.cast_nonneg (α:=ℝ) M]
  · field_simp
    linarith only [hp,hv]

lemma epRPDilate_near (hM : 0 < M) (v : Fin r → ℕ) (ha : ∀ i, 0 ≤ a i)
    {P : epV r → Prop} (hp : ∀ᶠ z in 𝓝 a, P z) :
    ∃ c : Fin r → ℕ, (∀ j, 0 < c j ∧ c j % M = v j % M) ∧
      ∃ D : ℕ, 0 < D ∧ P (epRPDilate c D) := by
  obtain ⟨ε,he,h⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨D,hD⟩ := exists_nat_gt (2/ε)
  have hd : 0 < D := by exact_mod_cast (show (0:ℝ) < D by exact lt_trans (by positivity) hD)
  refine ⟨_,epRPRound_mod hM D v a,M*D,by positivity,h ?_⟩
  apply mem_ball.mpr
  refine (epRPRound_near hM hd v ha).trans_lt ?_
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ he).mp hD

end EPHashCongr

section EPHashScalar
open Finset
open scoped Classical
variable {r b n D K : ℕ} {w : Fin b → ℝ} {a : epV r} {η C : ℝ} {c : Fin r → ℕ}

def epRPRev (x : Fin n → Fin r → Fin b) (j : Fin n) : Fin r → Fin b := x (Fin.rev j)

lemma epRPRev_inj : Function.Injective (epRPRev (n:=n) (r:=r) (b:=b)) := by
  intro x y he
  funext j
  simpa only [epRPRev,Fin.rev_rev] using congrFun he (Fin.rev j)

lemma epRPRev_weight (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (a : epV r)
    (u : Fin n → (Fin r → Fin b) → ℝ) (hu : ∀ j, u j ∈ ({epRPWeight w} : Set _))
    (x : Fin n → Fin r → Fin b) :
    ((epRPArray hw r).project (epDirMap a)).weight 0 (epRPRev x) = epRayWt u x := by
  have he : u = fun _ => epRPWeight w := funext fun j => Set.mem_singleton_iff.mp (hu j)
  rw [he]
  exact Equiv.prod_comp Fin.revPerm (fun j => epRPWeight w (x j))

lemma epRPRev_eval (hb : 0 < b) (c : Fin r → ℕ) (D : ℕ)
    (x : Fin n → Fin r → Fin b) :
    epForm (fun i => ((epRPBox hb le_rfl (epRPRev x) i).val:ℝ)) (epRPDilate c D) =
      epScalarVal b (epRPValue c) x / D := by
  simp only [epForm,epRPBox,epRPRev,Fin.rev_rev,epNatRay,Nat.cast_sum,Nat.cast_mul,
    Nat.cast_pow,epRPDilate,epScalarVal,epRPValue,sum_mul,mul_sum,Finset.sum_div]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

lemma epRPRev_dist (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 0 < b) (hD : 0 < D)
    (x y : Fin n → Fin r → Fin b)
    (h : |epScalarVal b (epRPValue c) x - epScalarVal b (epRPValue c) y| ≤ 1) :
    (b:ℝ)^n * ‖((epRPArray hw r).project (epDirMap (epRPDilate c D))).out b 0 (epRPRev x) -
      ((epRPArray hw r).project (epDirMap (epRPDilate c D))).out b 0 (epRPRev y)‖ ≤ b := by
  rw [epRPArray_dist hw hb le_rfl]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  have he (z u : Fin r → Fin (b^n)) : epForm (epHashDiff z u) (epRPDilate c D) =
      epForm (fun i => ((z i).val:ℝ)) (epRPDilate c D) -
      epForm (fun i => ((u i).val:ℝ)) (epRPDilate c D) := by
    simp only [epForm,epHashDiff,sub_mul,sum_sub_distrib]
  rw [he,epRPRev_eval,epRPRev_eval,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) D),
    div_le_one (by positivity)]
  exact h.trans (by exact_mod_cast hD)

lemma epRPArray_scalar (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hb : 0 < b) (hD : 0 < D)
    (hK : b ≤ K) (h : ((epRPArray hw r).project (epDirMap (epRPDilate c D))).Rate b K
      (-(η * Real.log b)) C) :
    epScalarTube b (epRPValue c) {epRPWeight w} η := by
  intro ε he
  refine ⟨C,?_⟩
  intro n u hu S hs
  have ht := h 0 n (S.image epRPRev)
  have hg : ((epRPArray hw r).project (epDirMap (epRPDilate c D))).Small b 0 n (20*K)
      (S.image epRPRev) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨u,huu,rfl⟩ := mem_image.mp hy
    exact (epRPRev_dist hw hb hD a u (hs a ha u huu)).trans (by exact_mod_cast (by omega : b ≤ 20*K))
  have hh := ht hg
  rw [sum_image epRPRev_inj.injOn] at hh
  refine le_trans (le_of_eq ?_) (hh.trans (Real.exp_le_exp.mpr ?_))
  · exact sum_congr rfl fun x _ => (epRPRev_weight hw _ u hu x).symm
  · linarith only [mul_nonneg (mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n))
      (Real.log_natCast_nonneg b)]

end EPHashScalar

section EPHashLine
open Finset Filter
open scoped Classical Topology
variable {ι : Type*} [Fintype ι] {b : ι → ℕ} {ζ : ι → ℝ}

lemma epRP_good {r : ℕ} {w : ∀ i, Fin (b i) → ℝ} (hb : ∀ i, 1 < b i)
    (hw : ∀ i z, 0 ≤ w i z ∧ w i z ≤ 1) (hm : ∀ i, (∑ z, w i z)^r ≤ b i) :
    epRPGood r b w := by
  intro η he M hM v
  let B := univ.sup b + 1
  have hB : 0 < B := Nat.succ_pos _
  have hB' (i : ι) : b i ≤ B := (le_sup (mem_univ i)).trans (Nat.le_succ _)
  have hu : 0 < epHashU r B := by unfold epHashU; positivity
  obtain ⟨a,ha⟩ := epBoxSep_exists r hB
  have hp : ∀ᶠ q : epV r in 𝓝 a, ∀ i, ∃ K : ℕ, b i ≤ K ∧ ∃ C : ℝ,
      ((epRPArray (hw i) r).project (epDirMap q)).Rate (b i) K (-(η * Real.log (b i))) C := by
    rw [eventually_all]
    exact fun i => epRPArray_near (hw i) (hb i) (hB' i) (hm i) hu ha
      (neg_neg_of_pos (mul_pos he (ep_log_pos (hb i))))
  obtain ⟨c,hc,D,hD,h⟩ := epRPDilate_near hM v (fun i => zero_le_one.trans (ha.1 i).1) hp
  refine ⟨c,hc,?_⟩
  intro i
  obtain ⟨K,hK,C,hh⟩ := h i
  exact epRPArray_scalar (hw i) (Nat.zero_lt_of_lt (hb i)) hD hK hh

lemma epRP_line {r : ℕ} {w : ∀ i, Fin (b i) → ℝ} (hb : epIndependentRadices b)
    (hw : ∀ i z, 0 ≤ w i z ∧ w i z ≤ 1)
    (hm : ∀ i, ζ i ≤ 1 ∧ (∑ z, w i z)^r ≤ Real.exp (ζ i * Real.log (b i)))
    (hs : (∑ i, ζ i)+1 ≤ Fintype.card ι) {ε : ℝ} (he : 0 < ε) :
    ∀ M : ℕ, 0 < M → ∀ v : Fin r → ℕ,
    ∃ c : Fin r → ℕ, (∀ j, 0 < c j ∧ c j % M = v j % M) ∧
      epLineBound b (fun _ => epRPValue c) (fun i => {epRPWeight (w i)}) ε := by
  intro M hM v
  have ht (i : ι) : (∑ z, w i z)^r ≤ b i := by
    refine (hm i).2.trans ?_
    have hh := Nat.zero_lt_of_lt (hb.1 i)
    exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (ep_log_pos (hb.1 i)).le (hm i).1)).trans_eq
      (Real.exp_log (by positivity))
  obtain ⟨η,hη,_,hη'⟩ := ep_small_factor he (Fintype.card ι)
  obtain ⟨c,hc,h⟩ := epRP_good hb.1 hw ht η hη M hM v
  refine ⟨c,hc,?_⟩
  let _ : ∀ i, Nonempty (Fin r → Fin (b i)) :=
    fun i => ⟨fun _ => ⟨0,Nat.zero_lt_of_lt (hb.1 i)⟩⟩
  let W (i : ι) : Set ((Fin r → Fin (b i)) → ℝ) := {epRPWeight (w i)}
  have hW : epTableFamily W := by
    refine ⟨fun _ => Set.finite_singleton _,?_⟩
    intro i p hp z
    rw [Set.mem_singleton_iff.mp hp]
    exact (epRPWeight_range (hw i) z).1
  have hd : epLineData b (fun _ => epRPValue c) W ζ (fun _ => η) := by
    intro i
    refine ⟨hη.le,(hm i).1.trans (le_add_of_nonneg_right hη.le),?_,h i⟩
    intro p hp
    rw [Set.mem_singleton_iff.mp hp,epRPWeight_sum]
    exact (hm i).2
  refine (epLine_bound hb hW hd).mono (max_le ?_ ?_)
  · rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
    exact hη'.le
  · exact (sub_nonpos.mpr hs).trans he.le

end EPHashLine

section ETFlag
open Finset
open scoped Classical

variable {Ω A B C : Type*} [Fintype Ω] (p : epLaw Ω) (F : Ω → Bool)
  (X : Ω → A) (Y : Ω → B)

lemma epLaw.et_event_cost (Z : Ω → C) :
    p.Hc X Y ≤ p.Hc X (epJoint Z Y) + p.H Z := by
  have hh : p.Hc X Y ≤ p.Hc (epJoint Z X) Y :=
    p.Hc_le_of_ref ((p.ref_snd _ _).trans (p.ref_snd _ _))
  rw [p.Hc_chain,p.Hc_joint_symm X _ _] at hh
  exact hh.trans ((add_le_add (p.Hc_le_H _ _) le_rfl).trans_eq (add_comm _ _))

lemma epLaw.et_flag_mass :
    (p.slice F false).mass + (p.slice F true).mass = p.mass := by
  simp only [epLaw.mass,← sum_add_distrib,epLaw.slice_w]
  apply sum_congr rfl
  intro i _
  cases F i <;> simp

lemma epLaw.et_flag :
    p.Hc X (epJoint F Y) = (p.slice F false).Hc X Y + (p.slice F true).Hc X Y := by
  rw [p.Hc_joint_eq_sum, sum_subset (subset_univ (p.vals F)) (fun b _ hb => ?_)]
  · rw [Fintype.sum_bool,add_comm]
  · have hh : (p.slice F b).Ref Y X := by
      intro i j hi _ _
      obtain ⟨he,hp⟩ := (p.slice_pos _ _ _).mp hi
      exact (hb (p.mem_vals.mpr ⟨_,hp,he⟩)).elim
    exact (p.slice F b).Hc_of_ref hh

lemma epLaw.et_binary :
    p.Hc X Y ≤ (p.slice F false).Hc X Y + (p.slice F true).Hc X Y + p.mass * Real.log 2 := by
  have hh := p.et_event_cost X Y F
  rw [p.et_flag] at hh
  exact hh.trans (add_le_add le_rfl (by simpa using p.H_le_fintype F))

lemma epLaw.et_flag_Ic (Z : Ω → C) :
    (p.slice F true).Ic X Y Z ≤ p.Ic X Y Z + p.mass * Real.log 2 := by
  have h₁ := p.Hc_antitone X (p.ref_snd F Z)
  rw [p.et_flag] at h₁
  have h₂ := p.et_binary F X (epJoint Z Y)
  have h₃ := (p.slice F false).Ic_nn X Y Z
  unfold epLaw.Ic at *
  linarith only [h₁,h₂,h₃]

lemma epLaw.et_flag_Hc (h : (p.slice F false).Ref Y X) :
    p.Hc X Y ≤ (p.slice F true).Hc X Y + p.mass * Real.log 2 := by
  have hh := p.et_binary F X Y
  rwa [(p.slice F false).Hc_of_ref h,zero_add] at hh

lemma epLaw.et_flag_bound {u v : ℝ} (h : (p.slice F false).Hc X Y ≤ (p.slice F false).mass * u)
    (h' : (p.slice F true).Hc X Y ≤ (p.slice F true).mass * v) :
    p.Hc X Y ≤ p.mass * (v + Real.log 2) + p.atom F false * (u-v) := by
  have hh := (p.et_binary F X Y).trans (add_le_add (add_le_add h h') le_rfl)
  rw [← p.et_flag_mass F] at hh
  rw [← p.et_flag_mass F]
  simp only [epLaw.mass_slice] at hh ⊢
  exact hh.trans_eq (by ring)

lemma epLaw.et_grid_sum (hb : 0 < 2) (V : Ω → epV 1)
    (n k l T m : ℕ) (ht : T+k+l ≤ m) :
    l * (p.H (epCell 2 (n+m) ∘ V) - p.H (epCell 2 n ∘ V) -
      p.mass*(m-T:ℝ)*epBrMax 2 1 1) ≤
    ∑ i ∈ range T, p.Hc (epCell 2 (n+i+k+l) ∘ V) (epCell 2 (n+i+k) ∘ V) := by
  rcases p.mass_nn.eq_or_lt with hh|hh
  · have hv {B : Type} (Y : Ω → B) : p.H Y = 0 := by
      have h : p.vals Y = ∅ := by
        ext y
        simp only [notMem_empty,iff_false]
        intro hy
        exact (p.atom_pos_of_mem hy).not_ge ((p.atom_le_mass _ _).trans_eq hh.symm)
      rw [p.H_eq_sum,h,sum_empty]
    simp only [epLaw.Hc,hv,← hh,zero_mul,sub_zero,mul_zero,sum_const_zero,le_refl]
  · have h₁ := mul_le_mul_of_nonneg_left (p.norm.grid_sum_lo (p.mass_norm hh) hb V n k l T m ht)
      hh.le
    rw [mul_sum] at h₁
    simp only [Hc_norm,H_norm,mul_inv_cancel_left₀ hh.ne'] at h₁
    refine le_trans ?_ h₁
    conv_rhs =>
      rw [mul_left_comm p.mass,mul_sub p.mass,mul_sub p.mass,
        mul_inv_cancel_left₀ hh.ne',mul_inv_cancel_left₀ hh.ne',← mul_assoc p.mass]

end ETFlag

section ETDefect
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K : ℕ}

noncomputable def epDig.etZ (E : epDig A 1) (W : ℕ → Ω → A) (t n : ℕ) :=
  epCell 2 n ∘ E.image 2 W t n

noncomputable def epDig.etF (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)
    (K t n : ℕ) :=
  2 * p.winH W t n - p.H (E.etZ W t n) + 2 * epGeoCost 1 K

noncomputable def epDig.etDrop (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)
    (K t n m : ℕ) :=
  E.etF p W K t n + E.etF p W K (t+n) m - E.etF p W K t (n+m)

variable (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)

lemma epDig.etF_bound (K t n : ℕ) :
    2 * epGeoCost 1 K ≤ E.etF p W K t n ∧
    E.etF p W K t n ≤ 2*p.winH W t n + 2*epGeoCost 1 K := by
  have hh : p.H (E.etZ W t n) ≤ p.winH W t n := p.H_le_of_ref (E.ref_cell _ _ _ _ _ _)
  unfold etF
  constructor <;> linarith only [hh,p.winH_nn W t n,p.H_nn (E.etZ W t n)]

lemma epDig.etF_nn (K t n : ℕ) : 0 ≤ E.etF p W K t n :=
  (mul_nonneg (by norm_num) (epGeoCost_nn _ _)).trans (E.etF_bound p W K t n).1

lemma epDig.et_info (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K) (t n m : ℕ) :
    p.Ic (epWin W t n) (E.snap 2 W t (n+m)) (E.etZ W t n) + p.cut W t n m ≤
      E.etDrop p W K t n m := by
  let X := E.snap 2 W t (n+m)
  let Y := E.etZ W t n
  let Z := epWin W t n
  let V := epCell 2 (n+m) ∘ E.tail 2 W t n m
  have hx : p.H X ≤ p.H (E.etZ W t (n+m)) :=
    p.H_le_of_ref (fun _ _ _ _ h => congrArg (epCorner 2 (n+m)) h)
  have hy : p.Hc Y X ≤ epGeoCost 1 K := by
    simpa only [X,Y,etZ,hp,one_mul] using E.snap_prefix (W:=W) p hK (by decide : 1 < 2) he t n m
  have hv : p.Hc V (epJoint Z X) ≤ epGeoCost 1 K := by
    simpa only [hp,one_mul] using E.snap_tail (W:=W) p hK (by decide : 1 < 2) t n m
  have h₁ : p.Hc V Z ≤ p.Hc X Z + p.Hc V (epJoint Z X) := by
    rw [← p.Hc_chain]
    exact p.Hc_le_of_ref ((p.ref_snd _ _).trans (p.ref_snd _ _))
  have h₂ : p.H V - p.Hc V Z ≤ p.cut W t n m := by
    have hV : p.Ref (epWin W (t+n) m) V :=
      fun i j hi hj h => congrArg (epCell 2 (n+m)) (E.ref_tail 2 p W t n m i j hi hj h)
    change p.I V Z ≤ p.I Z _
    rw [p.I_symm V Z]
    exact p.I_le_of_ref _ hV
  have h₃ : p.cut W t n m = p.winH W t n + p.winH W (t+n) m - p.winH W t (n+m) :=
    p.winH_I W t n m
  have h₄ : V = E.etZ W (t+n) m := E.tail_cell (by decide) W t n m m
  change p.Ic Z X Y + _ ≤ _
  rw [p.Ic_of_ref_eq Z X Y (E.ref_cell _ _ _ _ _ _),p.Hc_three X Y,etDrop,etF,etF,etF]
  rw [← h₄]
  change _ ≤ 2 * p.winH W t n - p.H Y + _ + _ - _
  linarith only [hx,hy,hv,h₁,h₂,h₃]

lemma epDig.et_cut (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K) (t n m : ℕ) :
    p.cut W t n m ≤ E.etDrop p W K t n m :=
  (le_add_of_nonneg_left (p.Ic_nn _ _ _)).trans (E.et_info p W hp hK he t n m)

lemma epDig.et_subadd (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K) (t n m : ℕ) :
    E.etF p W K t (n+m) ≤ E.etF p W K t n + E.etF p W K (t+n) m :=
  sub_nonneg.mp ((p.cut_nn W t n m).trans (E.et_cut p W hp hK he t n m))

lemma epDig.et_flag_info (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (F : Ω → Bool) (t n m : ℕ) :
    (p.slice F true).Ic (epWin W t n) (E.snap 2 W t (n+m)) (E.etZ W t n) +
      (p.slice F true).Ic (epWin W t n) (E.tail 2 W t n m) (E.etZ W t n) ≤
        E.etDrop p W K t n m + 2*Real.log 2 := by
  have hh := add_le_add (p.et_flag_Ic F (epWin W t n) (E.snap 2 W t (n+m)) (E.etZ W t n))
    (p.et_flag_Ic F (epWin W t n) (E.tail 2 W t n m) (E.etZ W t n))
  have hv : p.Ic (epWin W t n) (E.tail 2 W t n m) (E.etZ W t n) ≤ p.cut W t n m :=
    E.tail_info p W 2 t n m
  rw [hp,one_mul] at hh
  exact hh.trans (by linarith only [hv,E.et_info p W hp hK he t n m])

end ETDefect

section ETCell
open Finset
open scoped Classical
variable {Ω A B C : Type*} [Fintype Ω] {K n a k m t : ℕ}

lemma epLaw.et_Hc_chain (p : epLaw Ω) (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    p.Hc X Z ≤ p.Hc Y Z + p.Hc X (epJoint Z Y) := by
  rw [← p.Hc_chain]
  exact p.Hc_le_of_ref ((p.ref_snd _ _).trans (p.ref_snd _ _))

variable (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)

omit [Fintype Ω] in
lemma epDig.et_trunc_rev (he : E.Bounded K) (h : k ≤ m) (t : ℕ) (i j : Ω) :
    (2:ℝ)^k * ‖E.image 2 W t m i - E.image 2 W t m j‖ ≤
    (2:ℝ)^k * ‖E.image 2 W t k i - E.image 2 W t k j‖ + 4*K := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  let X := E.image 2 W t k
  let Y := E.tail 2 W t k r
  have hh : ‖X i + Y i - (X j + Y j)‖ ≤ ‖X i-X j‖ + ‖Y i‖ + ‖Y j‖ := by
    rw [show X i + Y i - (X j + Y j) = X i-X j+(Y i-Y j) by abel]
    linarith only [norm_add_le (X i-X j) (Y i-Y j),norm_sub_le (Y i) (Y j)]
  rw [image_add,image_add]
  change (2:ℝ)^k * ‖X i+Y i-(X j+Y j)‖ ≤ (2:ℝ)^k * ‖X i-X j‖ + 4*K
  have hi : (2:ℝ)^k * ‖Y i‖ ≤ 2*K := E.tail_norm (by positivity) he (by decide : 1 < 2) W t k r i
  have hj : (2:ℝ)^k * ‖Y j‖ ≤ 2*K := E.tail_norm (by positivity) he (by decide : 1 < 2) W t k r j
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^k),hi,hj]

lemma epDig.et_cell (hK : 1 ≤ K) (he : E.Bounded K) (t : ℕ) (hn : n ≤ a) (hk : a+k ≤ n+m) :
    let U := epWin W t a
    let V := epCell 2 (a+k) ∘ E.tail 2 W t n m
    let Z := E.etZ W (t+a) k
    p.Hc Z (epJoint U V) ≤ p.mass * epGeoCost 1 K ∧
    p.Hc V (epJoint U Z) ≤ p.mass * epGeoCost 1 K := by
  intro U V Z
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show a ≤ n+m by omega)
  have heq {i j : Ω} (h : U i = U j) :
      (2:ℝ)^(a+k) * ‖E.tail 2 W t n m i - E.tail 2 W t n m j‖ =
      (2:ℝ)^k * ‖E.image 2 W (t+a) r i - E.image 2 W (t+a) r j‖ := by
    rw [E.tail_sub W hn h,hr]
    exact E.image_scaled (by decide) W t a r k h
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · have hh (i j : Ω) (_ : 0 < p.w i) (_ : 0 < p.w j) (h : epJoint U V i = epJoint U V j) :
        (2:ℝ)^k * ‖E.image 2 W (t+a) k i - E.image 2 W (t+a) k j‖ ≤ ((24*K:ℕ):ℝ) := by
      have h₁ : (2:ℝ)^(a+k) * ‖E.tail 2 W t n m i - E.tail 2 W t n m j‖ < 1 :=
        epCell_close (congrArg Prod.snd h)
      rw [heq (congrArg Prod.fst h)] at h₁
      have h₂ := E.trunc (by positivity) he (by decide : 1 < 2) W (by omega : k ≤ r) (t+a) i j
      push_cast at h₂ ⊢
      linarith only [h₁,h₂,hK']
    simpa only [Z,etZ,epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using p.Hc_cell_le _ _ hh
  · have hh (i j : Ω) (_ : 0 < p.w i) (_ : 0 < p.w j) (h : epJoint U Z i = epJoint U Z j) :
        (2:ℝ)^(a+k) * ‖E.tail 2 W t n m i - E.tail 2 W t n m j‖ ≤ ((24*K:ℕ):ℝ) := by
      have h₁ : (2:ℝ)^k * ‖E.image 2 W (t+a) k i - E.image 2 W (t+a) k j‖ < 1 :=
        epCell_close (congrArg Prod.snd h)
      rw [heq (congrArg Prod.fst h)]
      have h₂ := E.et_trunc_rev W he (by omega : k ≤ r) (t+a) i j
      push_cast at h₂ ⊢
      linarith only [h₁,h₂,hK']
    simpa only [V,epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using p.Hc_cell_le _ _ hh

lemma epDig.et_lower (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (t : ℕ) (hn : n ≤ a) (hk : a+k ≤ n+m) :
    2*p.Hc (epWin W (t+a) k) (epWin W t a) - E.etF p W K (t+a) k ≤
      p.Hc (epCell 2 (a+k) ∘ E.tail 2 W t n m)
        (epJoint (epCell 2 a ∘ E.tail 2 W t n m) (epWin W t a)) := by
  let U := epWin W t a
  let V := epCell 2 (a+k) ∘ E.tail 2 W t n m
  let Y := epCell 2 a ∘ E.tail 2 W t n m
  let Z := E.etZ W (t+a) k
  let W' := epWin W (t+a) k
  have hh : p.Hc Z (epJoint U V) ≤ p.mass * epGeoCost 1 K := (E.et_cell p W hK he t hn hk).1
  have hy : p.Hc Y U ≤ p.mass * epGeoCost 1 K := E.tail_coarse p (by decide) he hn (by omega)
  have hz : p.Ref W' Z := E.ref_cell _ _ _ _ _ _
  have hx := p.Hc_antitone W' (p.ref_snd U Z)
  rw [p.Hc_of_ref_eq _ _ hz] at hx
  have h₀ : p.Hc V (epJoint U Y) = p.Hc V (epJoint Y U) := p.Hc_joint_symm _ _ _
  rw [hp,one_mul] at hh hy
  change 2*p.Hc W' U - (2*p.H W' - p.H Z + 2*epGeoCost 1 K) ≤ p.Hc V (epJoint Y U)
  linarith only [h₀,hx,hy,hh,p.Hc_le_H W' U,p.et_Hc_chain W' Z U,p.et_Hc_chain Z V U,
    p.et_Hc_chain V Y U]

end ETCell

section ETList
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K n a k m t : ℕ}

noncomputable def epStep.etFee (S : epStep 2 0) := S.gap + Real.log 2 + Real.log 3

def epDig.etList (E : epDig A 1) (W : ℕ → Ω → A)
    (K t : ℕ) (S : epStep 2 0) (good : Ω → Bool) :=
  ∃ V : Finset (epZ 1),
    (V.card:ℝ) ≤ Real.exp (S.k*Real.log 2 - S.gap - Real.log 2 - epGeoCost 1 K) ∧
    ∀ x, good x = true → E.etZ W t S.k x ∈ V

variable (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)

lemma epDig.etList_upper (hK : 1 ≤ K) (he : E.Bounded K) {S : epStep 2 0}
    {good : Ω → Bool} (hn : n ≤ a) (hk : a+S.k ≤ n+m)
    (hl : E.etList W K (t+a) S good) :
    let U := epWin W t a
    let V := epCell 2 (a+S.k) ∘ E.tail 2 W t n m
    let Y := epCell 2 a ∘ E.tail 2 W t n m
    p.Hc V (epJoint Y U) - p.atom good false * S.etFee + p.mass * S.gap ≤
      p.mass * (S.k * Real.log 2) := by
  intro U V Y
  let Z := E.etZ W (t+a) S.k
  let q := p.slice good true
  let q₀ := p.slice good false
  let M := (S.k:ℝ)*Real.log 2
  obtain ⟨L,hL,hL'⟩ := hl
  have hh : q.H Z ≤ q.mass * (M-S.gap-Real.log 2-epGeoCost 1 K) := by
    have hu : q.vals Z ⊆ L := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := q.mem_vals.mp hz
      exact hL' x ((p.slice_pos _ _ _).mp hx).1
    have hcard : ((q.vals Z).card:ℝ) ≤ (L.card:ℝ) := by exact_mod_cast card_le_card hu
    simpa only [Real.log_exp] using q.H_le_card Z (Real.exp_pos _) (hcard.trans hL)
  have h₁ : q.Hc V (epJoint Y U) ≤ q.mass * (M-S.gap-Real.log 2) := by
    have ha := q.Hc_antitone V (q.ref_snd Y U)
    have hb : q.Hc V (epJoint U Z) ≤ q.mass * epGeoCost 1 K := (E.et_cell q W hK he t hn hk).2
    exact ha.trans ((q.et_Hc_chain V Z U).trans
      ((add_le_add ((q.Hc_le_H _ _).trans hh) hb).trans_eq (by ring)))
  have h₀ : q₀.Hc V (epJoint Y U) ≤ q₀.mass * (Real.log 3 + M) := by
    apply (q₀.Hc_antitone V (q₀.ref_fst Y U)).trans
    simpa only [V,Y,M,Nat.cast_one,Nat.cast_ofNat,one_mul] using
      q₀.Hc_children (E.tail 2 W t n m) 2 a S.k (by decide)
  have h := p.et_flag_bound good V (epJoint Y U) h₀ h₁
  unfold epStep.etFee
  change _ ≤ p.mass * M
  linarith only [h]

lemma epDig.et_move (hK : 1 ≤ K) (he : E.Bounded K) {S : epStep 2 0}
    (hs : 0 ≤ S.etFee) {good : Ω → Bool} (hn : n ≤ a) (hk : a+S.k+S.r ≤ n+m)
    (hl : E.etList W K (t+a) S good) :
    let U := epWin W t a
    let A₁ := E.image 2 W t n
    let B₁ := E.tail 2 W t n m
    let X := E.snap 2 W t (n+m)
    let V := epCell 2 (a+S.k) ∘ B₁
    let Y := epCell 2 a ∘ B₁
    S.γ * (p.Hc (epCell 2 (a+S.k+S.l) ∘ A₁) (epCell 2 (a+S.k) ∘ A₁) - p.mass*S.th) ≤
      p.Ic V U Y + p.atom good false * S.etFee + S.c *
       (p.Ic (epCell 2 (a+S.k+S.r) ∘ A₁) X (epCell 2 (a+S.k) ∘ A₁) +
        p.Ic (epCell 2 (a+S.k+S.r) ∘ A₁) B₁ (epCell 2 (a+S.k) ∘ A₁)) := by
  intro U A₁ B₁ X V Y
  let F := epCell 2 (a+S.k) ∘ A₁
  let J (z : epZ 1) := (p.slice F z).Hc V (epJoint Y U) - (p.slice F z).atom good false * S.etFee
  have hx (i : Ω) (_ : 0 < p.w i) :
      ((2:ℕ):ℝ)^(a+S.k+S.r) * ‖X i-(A₁ i + B₁ i)‖ ≤ 1 := by
    have hh := epSnap_upper (by decide : 0 < 2) hk (E.image 2 W t (n+m) i)
    rw [norm_sub_rev]
    exact (show A₁ i + B₁ i = E.image 2 W t (n+m) i from (E.image_add _ _ _ _ _ _).symm) ▸ hh
  have hb (z : epZ 1) (_ : z ∈ p.vals F) :
      J z ≤ (p.slice F z).Hc V Y :=
    (sub_le_self _ (mul_nonneg ((p.slice F z).atom_nn _ _) hs)).trans
      ((p.slice F z).Hc_le_Hc _ _ _)
  have hP (z : epZ 1) (_ : z ∈ p.vals F) (j : Fin 1) (u : epV 1) (_ : ‖u‖ ≤ 1) :
      J z + p.atom F z * S.gap ≤
        (p.slice F z).Hc (epCell 2 (a+S.k) ∘ epAxis j u ∘ B₁) Y +
          p.atom F z * (S.k * Real.log ((2:ℕ):ℝ)) := by
    have hh := E.etList_upper (p.slice F z) W hK he hn (by omega : a+S.k ≤ n+m) hl
    have hh' : J z + p.atom F z * S.gap ≤ p.atom F z * (S.k * Real.log 2) := hh
    simpa only [Nat.cast_ofNat] using hh'.trans
      (le_add_of_nonneg_left ((p.slice F z).Hc_nn (epCell 2 (a+S.k) ∘ epAxis j u ∘ B₁) Y))
  have h := p.project_average (d:=0) (by decide : 0 < 2) a S.k S.l S.r S.hd S.hd'
    S.hr S.hγ S.hcc S.hcγ A₁ B₁ X J hx hb hP
  have hr : p.Ref U F := (epWin_ref p W le_rfl (by omega)).trans (E.ref_cell _ _ _ _ _ _)
  have heq : ∑ z ∈ p.vals F, J z = p.Hc V (epJoint Y U) - p.atom good false * S.etFee := by
    unfold J
    simp only [sum_sub_distrib,← sum_mul,← p.Hc_joint_eq_sum,epLaw.atom_eq_E,p.sum_slice_E]
    rw [p.Hc_right_eq_of_ref V (p.ref_snd F _) (((p.ref_snd _ _).trans hr).pair (p.ref_refl _))]
  rw [heq] at h
  conv_rhs => lhs; lhs; unfold epLaw.Ic
  refine (le_sub_iff_add_le'.mpr h).trans_eq ?_
  unfold V Y
  ring

end ETList

section ETToll
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A] {K n k m t T : ℕ}

noncomputable def epLaw.etToll (p : epLaw Ω) (W : ℕ → Ω → A)
    (B : Ω → epV 1) (t a k : ℕ) :=
  p.Ic (epCell 2 (a+k) ∘ B) (epWin W t a) (epCell 2 a ∘ B)

lemma epLaw.et_window_lb (p : epLaw Ω) (W : ℕ → Ω → A) (hp : p.mass = 1)
    (t n : ℕ) (hk : T+k ≤ m) :
    k * (p.winH W t (n+m) - p.winH W t n - (m-T:ℝ)*Real.log (Fintype.card A)) ≤
      ∑ i ∈ range T, p.Hc (epWin W (t+(n+i)) k) (epWin W t (n+i)) := by
  let f (i : ℕ) := p.winH W t (n+i)
  have hh (i j : ℕ) (hij : i ≤ j) (_ : j ≤ m) :
      f j - f i ≤ (j-i:ℝ)*Real.log (Fintype.card A) := by
    have hu := p.winH_step W hp t (n+i) (n+j) (by omega)
    rw [Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub] at hu
    exact hu
  have he := ep_sum_diff_lb f T k m hk (Real.log_natCast_nonneg _) hh
  refine he.trans_eq (sum_congr rfl fun i _ => ?_)
  unfold f
  rw [← Nat.add_assoc,p.winH_chain,add_sub_cancel_left]

lemma epDig.et_toll_sum (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)
    (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K) (F : Ω → Bool)
    (t n : ℕ) (hk : T+k ≤ m) :
    ∑ i ∈ range T, (p.slice F true).etToll W (E.tail 2 W t n m) t (n+i) k ≤
      k*(E.etF p W K t n - E.etF p W K t (n+m)) +
      (∑ i ∈ range m, E.etF p W K (t+n+i) k) +
      k*E.etDrop p W K t n m + (m:ℝ)*Real.log 2 +
      2*k*(epGeoCost 1 K+(m-T:ℝ)*Real.log (Fintype.card A)) := by
  let B := E.tail 2 W t n m
  have h₀ (i : ℕ) (hi : i ∈ range T) :
      (p.slice F true).etToll W B t (n+i) k ≤
        p.Hc (epCell 2 (n+i+k) ∘ B) (epCell 2 (n+i) ∘ B) -
        2*p.Hc (epWin W (t+(n+i)) k) (epWin W t (n+i)) +
        E.etF p W K (t+n+i) k + Real.log 2 := by
    have hv := p.et_flag_Ic F (epCell 2 (n+i+k) ∘ B) (epWin W t (n+i)) (epCell 2 (n+i) ∘ B)
    rw [hp,one_mul] at hv
    have hl := E.et_lower p W hp hK he t (Nat.le_add_right n i)
      (by have := mem_range.mp hi; omega : n+i+k ≤ n+m)
    refine hv.trans (add_le_add ?_ le_rfl)
    rw [Nat.add_assoc t n i]
    unfold epLaw.Ic B
    linarith only [hl]
  have h₁ := sum_le_sum h₀
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at h₁
  refine h₁.trans ?_
  have h₂ := p.grid_sum_hi (by decide : 0 < 2) B n k T m hk
  have h₃ := p.et_window_lb W hp t n hk
  have h₄ : (∑ i ∈ range T, E.etF p W K (t+n+i) k) ≤ ∑ i ∈ range m, E.etF p W K (t+n+i) k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => E.etF_nn _ _ _ _ _)
  have h₅ : (T:ℝ)*Real.log 2 ≤ m*Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show T ≤ m by omega)) (Real.log_nonneg (by norm_num))
  have h₆ := mul_le_mul_of_nonneg_left (E.et_cut p W hp hK he t n m) (Nat.cast_nonneg (α:=ℝ) k)
  have h₇ : p.H (epCell 2 (n+m) ∘ B) =
      2*p.winH W (t+n) m + 2*epGeoCost 1 K - E.etF p W K (t+n) m := by
    unfold B
    rw [E.tail_cell (by decide),epDig.etF,epDig.etZ]
    ring
  rw [h₇] at h₂
  rw [epLaw.cut,p.winH_I] at h₆
  unfold etDrop at *
  linarith only [h₂,h₃,h₄,h₅,h₆]

end ETToll

section ETAggregate
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K n k m t T : ℕ} (E : epDig A 1) (p : epLaw Ω)
  (W : ℕ → Ω → A)

noncomputable def epDig.etGain (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A) (t n m : ℕ) :=
  p.H (epCell 2 (n+m) ∘ E.image 2 W t n) - p.H (E.etZ W t n)

lemma epDig.etGain_nn (t n m : ℕ) : 0 ≤ E.etGain p W t n m :=
  sub_nonneg.mpr (p.H_le_of_ref (p.ref_cell _ (by decide : 0 < 2) (Nat.le_add_right _ _)))

lemma epDig.et_aggregate (hK : 1 ≤ K) (he : E.Bounded K) {S : epStep 2 0}
    (hs : 0 ≤ S.etFee) {good : ℕ → Ω → Bool} (hk : T+S.k+S.r ≤ m)
    (hl : ∀ i ∈ range T, E.etList W K (t+(n+i)) S (good (t+n+i))) :
    let B := E.tail 2 W t n m
    let X := E.snap 2 W t (n+m)
    let Z := epWin W t n
    S.γ * (S.l * (E.etGain p W t n m - p.mass*(m-T:ℝ)*epBrMax 2 1 1) - T*(p.mass*S.th)) ≤
    (∑ i ∈ range T, p.etToll W B t (n+i) S.k) +
      (∑ i ∈ range T, p.atom (good (t+n+i)) false) * S.etFee +
      S.c * (S.r * p.Ic Z X (E.etZ W t n) + S.r * p.Ic Z B (E.etZ W t n)) := by
  intro B X Z
  let A₁ := E.image 2 W t n
  have hh (i : ℕ) (hi : i ∈ range T) := E.et_move p W hK he hs (Nat.le_add_right n i)
    (by have := mem_range.mp hi; omega : n+i+S.k+S.r ≤ n+m) (hl i hi)
  have hg := sum_le_sum hh
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    sum_sub_distrib,← sum_mul] at hg
  refine le_trans ?_ (hg.trans ?_)
  · refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) S.hγ
    exact p.et_grid_sum (by decide) A₁ n S.k S.l T m (by have := S.hlr; omega)
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) S.hcc)
    · exact p.grid_sum_I (by decide : 0 < 2) A₁ X Z (fun _ => E.ref_cell _ _ _ _ _ _) n S.k S.r T
    · exact p.grid_sum_I (by decide : 0 < 2) A₁ B Z (fun _ => E.ref_cell _ _ _ _ _ _) n S.k S.r T

noncomputable def epStep.etStart (S : epStep 2 0) (K : ℕ) (b : ℝ) :=
  2*S.k*(epGeoCost 1 K+(S.k+S.r:ℝ)*b) + 2*S.c*S.r*Real.log 2 +
    S.γ*S.l*(S.k+S.r:ℝ)*epBrMax 2 1 1

noncomputable def epStep.etSlope (S : epStep 2 0) := Real.log 2 + S.γ*S.th

noncomputable def epStep.etPrice (S : epStep 2 0) := (S.k:ℝ) + S.c*S.r

lemma epStep.etPrice_nn (S : epStep 2 0) : 0 ≤ S.etPrice := by
  have := S.hcc
  unfold etPrice
  positivity

lemma epDig.et_balance [Fintype A] [Nonempty A] (hp : p.mass = 1)
    (hK : 1 ≤ K) (he : E.Bounded K) {S : epStep 2 0}
    (hs : 0 ≤ S.etFee) (F : Ω → Bool) {good : ℕ → Ω → Bool} (hk : T+S.k+S.r = m)
    (hl : ∀ i ∈ range T, E.etList W K (t+(n+i)) S (good (t+n+i))) :
    S.γ * S.l * E.etGain (p.slice F true) W t n m ≤
      S.k*(E.etF p W K t n - E.etF p W K t (n+m)) +
      (∑ i ∈ range m, E.etF p W K (t+n+i) S.k) +
      S.etPrice * E.etDrop p W K t n m + m * S.etSlope +
      (∑ i ∈ range T, (p.slice F true).atom (good (t+n+i)) false) * S.etFee +
      S.etStart K (Real.log (Fintype.card A)) := by
  have hc := E.et_aggregate (p.slice F true) W hK he hs hk.le hl
  have ht := E.et_toll_sum p W hp hK he F t n (by omega : T+S.k ≤ m)
  have hi := mul_le_mul_of_nonneg_left (E.et_flag_info p W hp hK he F t n m)
    (mul_nonneg S.hcc (Nat.cast_nonneg (α:=ℝ) S.r))
  have hem : (p.slice F true).mass ≤ 1 := (p.atom_le_mass F true).trans_eq hp
  have htm : (T:ℝ) ≤ m := by exact_mod_cast (show T ≤ m by omega)
  have hth : 0 ≤ S.th := epBrThreshold_nn _ _ _ S.hd
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hem (Nat.cast_nonneg T)).trans
      ((mul_one _).le.trans htm)) hth) S.hγ
  have h₂ := mul_le_mul_of_nonneg_left hem
    (show 0 ≤ S.γ*S.l*((m:ℝ)-T)*epBrMax 2 1 1 from
      mul_nonneg (mul_nonneg (mul_nonneg S.hγ (Nat.cast_nonneg _)) (sub_nonneg.mpr htm))
        (epBrMax_nn _ _ _))
  have ht' : (S.k+S.r:ℝ) = (m:ℝ)-T := by rw [← hk,Nat.cast_add,Nat.cast_add]; ring
  unfold epStep.etPrice epStep.etStart epStep.etSlope
  rw [ht']
  linarith only [hc,ht,hi,h₁,h₂]

end ETAggregate

section ETTotal
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K L n k m t T : ℕ} (E : epDig A 1) (p : epLaw Ω)
  (W : ℕ → Ω → A)

noncomputable def epDig.etTotal (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)
    (K L n : ℕ) := ∑ t ∈ range L, E.etF p W K t n

lemma epDig.et_shift (hz : epPadded W L) (K h n : ℕ) :
    ∑ t ∈ range L, E.etF p W K (t+h) n ≤ E.etTotal p W K L n := by
  let f (t : ℕ) := E.etF p W K t n - 2*epGeoCost 1 K
  have hh (t : ℕ) : 0 ≤ f t := sub_nonneg.mpr (E.etF_bound p W K t n).1
  have hh' (t : ℕ) (ht : L ≤ t) : f t = 0 := by
    have hu := (E.etF_bound p W K t n).2
    rw [p.winH_padded W hz t n ht,mul_zero,zero_add] at hu
    exact le_antisymm (sub_nonpos.mpr hu) (hh t)
  have he := ep_sum_shift_le f hh hh' h
  simp only [f,sum_sub_distrib] at he
  unfold etTotal
  linarith only [he]

lemma epDig.et_total_nn (K L n : ℕ) : 0 ≤ E.etTotal p W K L n :=
  sum_nonneg fun t _ => E.etF_nn p W K t n

lemma epDig.et_total_bound [Fintype A] [Nonempty A] (hp : p.mass = 1) (K L n : ℕ) :
    E.etTotal p W K L n ≤ L * (2*(n*Real.log (Fintype.card A))+2*epGeoCost 1 K) := by
  have hv (t : ℕ) (_ : t ∈ range L) :
      E.etF p W K t n ≤ 2*(n*Real.log (Fintype.card A))+2*epGeoCost 1 K :=
    (E.etF_bound p W K t n).2.trans
      (add_le_add (mul_le_mul_of_nonneg_left (p.winH_le W hp t n) (by norm_num)) le_rfl)
  simpa only [etTotal,sum_const,card_range,nsmul_eq_mul] using sum_le_sum hv

lemma epDig.et_total_add (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (n m : ℕ) :
    E.etTotal p W K L (n+m) ≤ E.etTotal p W K L n + E.etTotal p W K L m := by
  apply le_trans (sum_le_sum (s:=range L) (fun t _ => E.et_subadd p W hp hK he t n m))
  rw [sum_add_distrib]
  exact add_le_add le_rfl (E.et_shift p W hz K n m)

lemma epDig.et_total_mul (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (n : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    E.etTotal p W K L (b*n) ≤ b * E.etTotal p W K L n := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact (E.et_total_add p W hp hK he hz _ _).trans (add_le_add ih le_rfl)

lemma epDig.et_total_drop (hz : epPadded W L) (K n m : ℕ) :
    ∑ t ∈ range L, E.etDrop p W K t n m ≤
      E.etTotal p W K L n + E.etTotal p W K L m - E.etTotal p W K L (n+m) := by
  simp only [etDrop,sum_sub_distrib,sum_add_distrib]
  exact sub_le_sub (add_le_add le_rfl (E.et_shift p W hz K n m)) le_rfl

lemma epDig.et_average [Fintype A] [Nonempty A] (hp : p.mass = 1) (hK : 1 ≤ K)
    (he : E.Bounded K) (hz : epPadded W L) {S : epStep 2 0} (hs : 0 ≤ S.etFee)
    (F : ℕ → Ω → Bool) {good : ℕ → Ω → Bool} (hk : T+S.k+S.r = m)
    (hl : ∀ a, E.etList W K a S (good a)) :
    S.γ * S.l * (∑ t ∈ range L, E.etGain (p.slice (F t) true) W t n m) ≤
      S.k*(E.etTotal p W K L n - E.etTotal p W K L (n+m)) +
      m * E.etTotal p W K L S.k +
      S.etPrice * (E.etTotal p W K L n + E.etTotal p W K L m - E.etTotal p W K L (n+m)) +
      L * (m * S.etSlope) +
      (∑ t ∈ range L, ∑ i ∈ range T, (p.slice (F t) true).atom (good (t+n+i)) false) * S.etFee +
      L * S.etStart K (Real.log (Fintype.card A)) := by
  have h := sum_le_sum (s:=range L) (fun t _ => E.et_balance (n:=n) (t:=t) p W hp hK he hs
    (F t) (good:=good) hk (fun i _ => by rw [← Nat.add_assoc]; exact hl _))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at h
  refine h.trans ?_
  have h₁ : ∑ t ∈ range L, ∑ i ∈ range m, E.etF p W K (t+n+i) S.k ≤
      m*E.etTotal p W K L S.k := by
    rw [sum_comm]
    simp only [Nat.add_assoc]
    simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range m) (fun i _ => E.et_shift p W hz K (n+i) S.k)
  have h₂ := mul_le_mul_of_nonneg_left (E.et_total_drop p W hz K n m) S.etPrice_nn
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) (le_of_eq (mul_left_comm _ _ _)))
    le_rfl) le_rfl

end ETTotal

section ETMiss
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] {h n m t T L : ℕ}

abbrev etHistory (Ω : Type*) := ℕ → ℕ → Ω → Bool
def etLonger (F : etHistory Ω) :=
  ∀ a h k, h ≤ k → ∀ x, F a h x = true → F a k x = true

noncomputable def epLaw.etMiss (p : epLaw Ω) (F : etHistory Ω) (L h : ℕ) :=
  ∑ t ∈ range L, p.atom (F t h) false

variable (p : epLaw Ω) {F : etHistory Ω}

lemma epLaw.etMiss_le (F : etHistory Ω) (hp : p.mass = 1) (L h : ℕ) :
    0 ≤ p.etMiss F L h ∧ p.etMiss F L h ≤ L := by
  constructor
  · exact sum_nonneg fun _ _ => p.atom_nn _ _
  · have hh (t : ℕ) (_ : t ∈ range L) := (p.atom_le_mass (F t h) false).trans_eq hp
    simpa only [etMiss,sum_const,card_range,nsmul_eq_mul,mul_one] using sum_le_sum hh

lemma epLaw.etMiss_mono (hl : etLonger F) (L : ℕ) (hn : h ≤ n) :
    p.etMiss F L n ≤ p.etMiss F L h := by
  apply sum_le_sum
  intro t _
  rw [p.atom_eq_E,p.atom_eq_E]
  apply p.E_mono
  intro x _
  have := hl t h n hn x
  split_ifs <;> simp_all

lemma epLaw.etMiss_charge (F : etHistory Ω) (hl : etLonger F) (hp : p.mass = 1)
    (a h k : ℕ) (hk : h ≤ k) (B : Finset ℕ) (g f : Ω → Bool)
    (hf : ∀ x, f x = true → F a k x = true)
    (hg : a ∉ B → ∀ x, F a h x = true → g x = true) :
    (p.slice f true).atom g false ≤ (if a ∈ B then (1:ℝ) else 0) +
      (p.atom (F a h) false - p.atom (F a k) false) := by
  rw [epLaw.atom_eq_E,p.atom_eq_E,p.atom_eq_E]
  have hc (x : ℝ) : x = p.E (fun _ => x) := by rw [p.E_const,hp,one_mul]
  conv_rhs => lhs; rw [hc (if a ∈ B then (1:ℝ) else 0)]
  rw [← p.E_sub,← p.E_add]
  have he (r : Ω → ℝ) :
      (p.slice f true).E r = p.E (fun x => if f x = true then r x else 0) := by
    simp [epLaw.E,epLaw.slice_w,mul_ite,ite_mul]
  rw [he]
  apply p.E_mono
  intro x _
  have := hl a h k hk x
  have hh : a ∉ B → F a h x = true → g x = true := fun h => hg h x
  specialize hf x
  clear hc
  split_ifs <;> simp_all

lemma epLaw.etMiss_sum (F : etHistory Ω) (hl : etLonger F) (hp : p.mass = 1)
    (hN : h ≤ n+m) (ht : T ≤ m) (B : Finset ℕ) (g f : ℕ → Ω → Bool)
    (hf : ∀ t i, i < T → ∀ x, f t x = true → t+n+i < L ∧ F (t+n+i) (n+m) x = true)
    (hg : ∀ a < L, a ∉ B → ∀ x, F a h x = true → g a x = true) :
    (∑ t ∈ range L, ∑ i ∈ range T, (p.slice (f t) true).atom (g (t+n+i)) false) ≤
      m*(B.card+(p.etMiss F L h - p.etMiss F L (n+m))) := by
  let R (a : ℕ) := (if a ∈ B then (1:ℝ) else 0) +
      (p.atom (F a h) false - p.atom (F a (n+m)) false)
  let X (a : ℕ) := if a < L then R a else 0
  have hnn (a : ℕ) : 0 ≤ R a :=
    (by
      have hh := p.etMiss_charge F hl hp a h (n+m) hN B (fun _ => true) (fun _ => false)
        (by simp) (by simp)
      exact (epLaw.atom_nn _ _ _).trans hh)
  have he : ∑ a ∈ range L, X a ≤ B.card + (p.etMiss F L h - p.etMiss F L (n+m)) := by
    rw [sum_congr rfl (show ∀ a ∈ range L, X a = R a from fun a ha => ite_eq_left (mem_range.mp ha))]
    simp only [R,sum_add_distrib,sum_sub_distrib,etMiss]
    refine add_le_add ?_ le_rfl
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card (fun _ ha => (mem_filter.mp ha).2))
  have hs (i : ℕ) (hi : i ∈ range T) :
      ∑ t ∈ range L, (p.slice (f t) true).atom (g (t+n+i)) false ≤
        B.card+(p.etMiss F L h - p.etMiss F L (n+m)) := by
    apply le_trans _ (le_trans (ep_sum_shift_le X
      (fun a => by unfold X; split; exact hnn a; exact le_rfl)
      (fun a ha => ite_eq_right (not_lt.mpr ha)) (n+i)) he)
    apply sum_le_sum
    intro t _
    rw [← Nat.add_assoc]
    unfold X
    split
    · rename_i h
      exact p.etMiss_charge F hl hp _ _ _ hN B _ _
        (fun x h => (hf t i (mem_range.mp hi) x h).2) (hg _ h)
    · rename_i h
      have hu (x : Ω) : ¬ f t x = true := fun hx => h (hf t i (mem_range.mp hi) x hx).1
      simp [atom,mass,slice_w,hu]
  rw [sum_comm]
  apply (sum_le_sum hs).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht)
    (add_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (p.etMiss_mono hl L hN)))

end ETMiss

section ETRate
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K L h n k m t T N : ℕ} (E : epDig A 1) (p : epLaw Ω)
  (W : ℕ → Ω → A) {F : etHistory Ω}

noncomputable def epDig.etCost (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A) (K L n : ℕ) :=
  E.etTotal p W K L n / (n*L:ℝ)

noncomputable def epDig.etRate (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)
    (F : etHistory Ω) (K L n : ℕ) :=
  E.etCost p W K L n + p.etMiss F L n / L

noncomputable def etBound (A : Type*) [Fintype A] (K : ℕ) :=
  2*Real.log (Fintype.card A) + 2*epGeoCost 1 K + 1

lemma epDig.et_total_eq (K : ℕ) (hL : 0 < L) (hn : 0 < n) :
    E.etTotal p W K L n = n*L*E.etCost p W K L n := by
  rw [etCost,mul_div_cancel₀ _ (by positivity : (n*L:ℝ) ≠ 0)]

lemma epDig.et_rate_bound [Fintype A] [Nonempty A] (hp : p.mass = 1) (hL : 0 < L)
    (F : etHistory Ω) (K n : ℕ) :
    E.etRate p W F K L n ∈ Set.Icc 0 (etBound A K) := by
  have hm := p.etMiss_le F hp L n
  have hh : 0 ≤ E.etCost p W K L n := div_nonneg (E.et_total_nn p W K L n) (by positivity)
  have he : E.etCost p W K L n ≤ 2*Real.log (Fintype.card A) + 2*epGeoCost 1 K := by
    have hg := epGeoCost_nn 1 K
    have hl := Real.log_natCast_nonneg (Fintype.card A)
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp only [etCost,Nat.cast_zero,zero_mul,div_zero]
      positivity
    rw [etCost,div_le_iff₀ (by positivity)]
    apply (E.et_total_bound p W hp K L n).trans
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ (L:ℝ)*epGeoCost 1 K)]
  exact ⟨add_nonneg hh (div_nonneg hm.1 (by positivity)),
    (add_le_add) he ((div_le_one (by positivity)).mpr hm.2)⟩

lemma epDig.et_cost_mono (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (hL : 0 < L) (hd : h ∣ n) (hn : 0 < n) :
    E.etCost p W K L n ≤ E.etCost p W K L h := by
  have hh := Nat.pos_of_dvd_of_pos hd hn
  obtain ⟨b,hb⟩ := hd
  rw [mul_comm] at hb
  have hb' : 1 ≤ b := by by_contra! h; rw [show b = 0 by omega,zero_mul] at hb; omega
  have hm := E.et_total_mul p W hp hK he hz h hb'
  rw [← hb,E.et_total_eq p W K hL hn,E.et_total_eq p W K hL hh] at hm
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n*L:ℝ))
  exact hm.trans_eq (by rw [hb,Nat.cast_mul]; ring)

lemma epDig.et_close (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (hL : 0 < L) (hl : etLonger F)
    (hd : h ∣ n) (hn : 0 < n) {ε : ℝ} (hε : E.etRate p W F K L h - E.etRate p W F K L n < ε) :
    E.etCost p W K L h - E.etCost p W K L n ≤ ε ∧
    p.etMiss F L h - p.etMiss F L n ≤ ε*L := by
  have h₁ := E.et_cost_mono p W hp hK he hz hL hd hn
  have h₂ := div_le_div_of_nonneg_right (p.etMiss_mono hl L (Nat.le_of_dvd hn hd))
    (Nat.cast_nonneg (α:=ℝ) L)
  unfold etRate at hε
  refine ⟨by linarith only [hε,h₂],?_⟩
  rw [← div_le_iff₀ (by positivity : 0 < (L:ℝ)),sub_div]
  linarith only [hε,h₁]

lemma epDig.et_coarse (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (hL : 0 < L) (hl : etLonger F) (hn : 0 < n)
    (hd : h ∣ k) (hd' : k ∣ n) (hm : n ∣ m) {ε : ℝ}
    (hε : E.etRate p W F K L h - E.etRate p W F K L (n+m) < ε) :
    k*(E.etTotal p W K L n - E.etTotal p W K L (n+m)) +
      m * E.etTotal p W K L k ≤ k*(n+m:ℝ)*L*ε ∧
    p.etMiss F L h - p.etMiss F L (n+m) ≤ ε*L := by
  have h₁ := E.et_close p W hp hK he hz hL hl
    ((hd.trans hd').trans (dvd_add (dvd_refl _) hm)) (by omega) hε
  refine ⟨?_,h₁.2⟩
  have hk := Nat.pos_of_dvd_of_pos hd' hn
  have h₂ := E.et_cost_mono p W hp hK he hz hL (hd.trans hd') hn
  have h₃ := E.et_cost_mono p W hp hK he hz hL hd hk
  rw [E.et_total_eq p W K hL hn,E.et_total_eq p W K hL (by omega : 0 < n+m),
      E.et_total_eq p W K hL hk,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left h₁.1 (by positivity : 0 ≤ (k:ℝ)*(n+m:ℝ)*L),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (k:ℝ)*n*L),
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (k:ℝ)*m*L)]

lemma epDig.et_fine (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (hL : 0 < L) (hl : etLonger F) (hn : 0 < n)
    (hm : n ∣ m) (hm' : 0 < m) {η : ℝ}
    (hη : E.etRate p W F K L n - E.etRate p W F K L (n+m) < η) :
    E.etTotal p W K L n + E.etTotal p W K L m - E.etTotal p W K L (n+m) ≤ (n+m:ℝ)*L*η := by
  have h₁ := E.et_close p W hp hK he hz hL hl (dvd_add (dvd_refl _) hm) (by omega) hη
  have h₂ := E.et_cost_mono p W hp hK he hz hL hm hm'
  rw [E.et_total_eq p W K hL hn,E.et_total_eq p W K hL hm',
    E.et_total_eq p W K hL (by omega : 0 < n+m),Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_left h₁.1 (by positivity : 0 ≤ (n+m:ℝ)*L),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (m:ℝ)*L)]

end ETRate

section ETWin
open Finset
open scoped Classical

def epStep.etWins (S : epStep 2 0) (A : Type*) [Fintype A] (K R n : ℕ)
    (τ ε η : ℝ) :=
  S.k+S.r ≤ R*n ∧ 0 ≤ S.etFee ∧
  (S.k*(1+R:ℝ)*ε + S.etPrice*(1+R:ℝ)*η + R*S.etSlope +
      2*R*ε*S.etFee)*n + S.etStart K (Real.log (Fintype.card A)) < S.γ*S.l*τ*n

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A] {K L h n R T : ℕ}
    (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A)
    {F : etHistory Ω} {S : epStep 2 0} {τ ε η : ℝ}

omit [Nonempty A] in
lemma epStep.et_final {B : ℝ} (hL : 0 < L) (hw : S.etWins A K R n τ ε η)
    (ha : τ*n*L ≤ B)
    (h : S.γ * S.l * B ≤
      S.k * (n+↑(R*n):ℝ)*L*ε +
      S.etPrice * ((n+↑(R*n):ℝ)*L*η) + L * (↑(R*n:ℕ) * S.etSlope) +
      (↑(R*n:ℕ)*(ε*L+ε*L))*S.etFee + L * S.etStart K (Real.log (Fintype.card A))) :
    False := by
  have hh := mul_lt_mul_of_pos_right hw.2.2 (by positivity : 0 < (L:ℝ))
  have hg := mul_le_mul_of_nonneg_left ha (mul_nonneg S.hγ (Nat.cast_nonneg (α:=ℝ) S.l))
  push_cast at h
  linarith only [hh,h,hg]

lemma epDig.et_impossible (hp : p.mass = 1) (hK : 1 ≤ K) (he : E.Bounded K)
    (hz : epPadded W L) (hL : 0 < L) (hl : etLonger F)
    (hn : 0 < n) (hR : 0 < R) (hd : h ∣ S.k) (hd' : S.k ∣ n)
    (hw : S.etWins A K R n τ ε η)
    (hε : E.etRate p W F K L h - E.etRate p W F K L (n+R*n) < ε)
    (hη : E.etRate p W F K L n - E.etRate p W F K L (n+R*n) < η)
    (f g : ℕ → Ω → Bool) (B : Finset ℕ) (hb : B.card ≤ ε*L)
    (hf : ∀ t i, i < R*n → ∀ x, f t x = true →
      t+n+i < L ∧ F (t+n+i) (n+R*n) x = true)
    (hg : ∀ a < L, a ∉ B → ∀ x, F a h x = true → g a x = true)
    (hg' : ∀ a, E.etList W K a S (g a))
    (ha : τ*n*L ≤ ∑ t ∈ range L, E.etGain (p.slice (f t) true) W t n (R*n)) : False := by
  let T := R*n-(S.k+S.r)
  have ht : T+S.k+S.r = R*n := by unfold T; have := hw.1; omega
  have h₀ := E.et_average (n:=n) p W hp hK he hz hw.2.1 f ht hg'
  have hm := dvd_mul_left n R
  obtain ⟨h₁,h₂⟩ := E.et_coarse p W hp hK he hz hL hl hn hd hd' hm hε
  have h₃ := E.et_fine p W hp hK he hz hL hl hn hm (by positivity) hη
  have h₄ := p.etMiss_sum (n:=n) F hl hp (Nat.le_of_dvd (by omega : 0 < n+R*n)
    ((hd.trans hd').trans (dvd_add (dvd_refl n) hm))) (by omega : T ≤ R*n) B g f
    (fun t i hi => hf t i (by omega)) hg
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left (add_le_add hb h₂) (Nat.cast_nonneg _))
  apply epStep.et_final hL hw ha
  exact h₀.trans (add_le_add (add_le_add (add_le_add (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₃ S.etPrice_nn)) le_rfl)
    (mul_le_mul_of_nonneg_right h₅ hw.2.1)) le_rfl)

end ETWin

section ETParam
open Finset Filter
open scoped Classical

variable {A : Type*} [Fintype A] {τ ζ ε : ℝ} {K R k l : ℕ}

lemma epStep.et_win_eventual (A : Type*) [Fintype A] (K : ℕ) (hR : 0 < R)
    {S : epStep 2 0} (hs : 0 ≤ S.etFee)
    (h : S.k*(1+R:ℝ)*ε + R*S.etSlope + 2*R*ε*S.etFee < S.γ*S.l*τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, S.etWins A K R n τ ε η := by
  obtain ⟨η,hη,_,hη'⟩ := ep_small_factor (sub_pos.mpr h) (S.etPrice*(1+R:ℝ))
  have hh : 0 < S.γ*S.l*τ -
      (S.k*(1+R:ℝ)*ε + S.etPrice*(1+R:ℝ)*η + R*S.etSlope + 2*R*ε*S.etFee) := by
    linarith only [hη']
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_ge_atTop (S.k+S.r),
    ep_eventually_scalar hh (S.etStart K (Real.log (Fintype.card A)))] with n hn hn'
  exact ⟨hn.trans (Nat.le_mul_of_pos_left _ hR),hs,by linarith only [hn']⟩

lemma epStep.et_step (K : ℕ) {δ x : ℝ} (hd : 0 < δ) (hd' : δ < 1)
    (hx : 0 < x) (hζ : x * epBrMax 2 1 l < ζ) :
    ∀ᶠ k : ℕ in atTop, ∃ S : epStep 2 0,
      S.k=k ∧ S.l=l ∧ S.δ=δ ∧ S.γ=x*k ∧ 0 ≤ S.etFee ∧
      S.gap + Real.log 2 + epGeoCost 1 K ≤ ζ*k ∧ S.etFee ≤ (ζ+Real.log 3)*k := by
  filter_upwards [ep_eventually_scalar (sub_pos.mpr hζ)
    (epGridError 1 0 + 1 + Real.log 2 + epGeoCost 1 K),eventually_ge_atTop 1] with k hk hk'
  obtain ⟨ν,hν,_,hν'⟩ := ep_small_factor zero_lt_one (epGridLoss 2 1 k)
  obtain ⟨r,hlr,hr⟩ := epBrNoise_small (by decide : 1 < 2) 1 l k hν
  let γ := x*k
  let c := γ * epBrMax 2 1 l / epBrInfo 2 1 r δ
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have hb' := epBrInfo_pos (by decide : 0 < 2) 1 r hd
  have hcc : 0 ≤ c := div_nonneg (mul_nonneg hγ (epBrMax_nn 2 1 l)) hb'.le
  have hcγ : γ*epBrMax 2 1 l ≤ c*epBrInfo 2 1 r δ :=
    le_of_eq (div_mul_cancel₀ _ hb'.ne').symm
  let S : epStep 2 0 := ⟨k,l,r,hlr,δ,ν,γ,c,0,hd.le,hd',hr,hγ,hcc,hcγ⟩
  have hg : S.gap + Real.log 2 + epGeoCost 1 K ≤ ζ*k := by
    change x*k * epBrMax 2 1 l + epGridError 1 0 + ν * epGridLoss 2 1 k + _ + _ ≤ _
    linarith only [hk,hν']
  have hl₂ := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hl₃ := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  refine ⟨S,rfl,rfl,rfl,rfl,?_,hg,?_⟩
  · have hg₀ : 0 ≤ epGridError 1 0 := by
      have := Real.log_nonneg (show (1:ℝ) ≤ 15 by norm_num)
      have := Real.log_nonneg (show (1:ℝ) ≤ 13 by norm_num)
      have := Real.log_nonneg (show (1:ℝ) ≤ 7 by norm_num)
      unfold epGridError
      positivity
    have := epBrMax_nn 2 1 l
    have := epGridLoss_nn 2 1 k
    change 0 ≤ γ * epBrMax 2 1 l + epGridError 1 0 + ν * epGridLoss 2 1 k + Real.log 2 + Real.log 3
    positivity
  · have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk'
    unfold etFee
    linarith only [hg,epGeoCost_nn 1 K,mul_le_mul_of_nonneg_left h₃ hl₃]

lemma epStep.et_parameters (A : Type*) [Fintype A] (K : ℕ)
    (hR : 0 < R) (hτ : 0 < τ) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k : ℕ in atTop, ∃ S : epStep 2 0,
      S.k = k ∧ S.gap + Real.log 2 + epGeoCost 1 K ≤ ζ*k ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, S.etWins A K R n τ ε η := by
  obtain ⟨l,hl⟩ := ep_choose_ceil hτ (R * (Real.log 2 + Real.log 3 + 1))
  obtain ⟨δ,hd,hd',hdm⟩ := ep_small_factor zero_lt_one (epBrMax 2 1 l)
  have he : 0 < l*τ - R * epBrThreshold 2 1 l δ := by
    have hh := mul_le_mul_of_nonneg_left hdm.le (Nat.cast_nonneg (α:=ℝ) R)
    simp only [epBrThreshold,Nat.cast_one,one_mul]
    unfold epBrMax at hh
    simp only [Nat.cast_one,one_mul,Nat.cast_ofNat] at hh ⊢
    linarith only [hl,hh]
  obtain ⟨x,hx,_,hxm⟩ := ep_small_factor hζ (epBrMax 2 1 l)
  obtain ⟨ε,hε,_,hε'⟩ := ep_small_factor (mul_pos hx he) ((1+R:ℝ)+2*R*(ζ+Real.log 3))
  let a := x*(l*τ-R*epBrThreshold 2 1 l δ) - ε*((1+R:ℝ)+2*R*(ζ+Real.log 3))
  have ha : 0 < a := sub_pos.mpr hε'
  refine ⟨ε,hε,?_⟩
  filter_upwards [ep_eventually_scalar ha (R * Real.log 2),et_step K hd hd' hx hxm] with k hk hs
  obtain ⟨S,hk',hl',hd'',hx',hfee,hgap,hfee'⟩ := hs
  refine ⟨S,hk',hgap,et_win_eventual A K hR hfee ?_⟩
  have hu := mul_le_mul_of_nonneg_left hfee' (by positivity : 0 ≤ 2*(R:ℝ)*ε)
  unfold etSlope th
  rw [hk',hx',hl',hd'']
  unfold a at hk
  linarith only [hu,hk]

end ETParam

section ETCompact
open Finset Filter
open scoped Classical

structure etTrial where
  S : epStep 2 0
  h : ℕ
  n : ℕ
  η : ℝ

def etTrial.Fits (X : etTrial) (R : ℕ) (ε : ℝ) (P : ℕ → ℝ) :=
  P X.h - P (X.n + R*X.n) < ε ∧ P X.n - P (X.n + R*X.n) < X.η

def etTrial.Admissible (X : etTrial) (A : Type*) [Fintype A] (K R : ℕ) (τ ζ ε : ℝ) :=
  0 < X.h ∧ 0 < X.S.k ∧ 0 < X.n ∧ X.h ∣ X.S.k ∧ X.S.k ∣ X.n ∧
  X.S.gap + Real.log 2 + epGeoCost 1 K ≤ ζ*X.S.k ∧ X.S.etWins A K R X.n τ ε X.η

lemma et_inf_mul (P : ℕ → ℝ) (hp : ∀ i, 0 ≤ P i) {δ : ℝ} (hd : 0 < δ)
    {k : ℕ} (hk : 0 < k) (B : ℕ) :
    ∃ n : ℕ, 0 < n ∧ B ≤ n ∧ k ∣ n ∧
       ∀ i : ℕ, 0 < i → B ≤ i → k ∣ i → P n - P i < δ := by
  let V := {n : ℕ | 0 < n ∧ B ≤ n ∧ k ∣ n}
  have hv : (P '' V).Nonempty :=
    ⟨_,(B+1)*k,⟨by positivity,by exact (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ hk),
      dvd_mul_left _ _⟩,rfl⟩
  have hb : BddBelow (P '' V) := ⟨0,fun _ ⟨i,_,he⟩ => (hp i).trans_eq he⟩
  obtain ⟨_,⟨n,⟨hn,hn',hn''⟩,rfl⟩,h⟩ := exists_lt_of_csInf_lt hv
    (lt_add_of_pos_right (sInf (P '' V)) hd)
  refine ⟨n,hn,hn',hn'',fun i hi hi' hi'' => ?_⟩
  have hm := csInf_le hb (show P i ∈ P '' V from ⟨i,⟨hi,hi',hi''⟩,rfl⟩)
  linarith only [hm,h]

lemma et_trials (A : Type*) [Fintype A] (K : ℕ) {R : ℕ} (hR : 0 < R)
    {τ ζ : ℝ} (hτ : 0 < τ) (hζ : 0 < ζ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (P : ℕ → ℕ → Prop) (Q : ℕ → Prop),
      (∀ h : ℕ, 0 < h → ∀ k : ℕ, 0 < k → ∃ j : ℕ, 0 < j ∧ k ∣ j ∧ P h j) →
      (∀ᶠ n in atTop, Q n) →
      ∃ U : Finset etTrial,
         (∀ X ∈ U, X.Admissible A K R τ ζ ε ∧ P X.h X.S.k ∧ Q X.n) ∧
         ∀ f : ℕ → ℝ, (∀ n, f n ∈ Set.Icc 0 (etBound A K)) → ∃ X ∈ U, X.Fits R ε f := by
  obtain ⟨ε,hε,he⟩ := epStep.et_parameters A K hR hτ hζ
  refine ⟨ε,hε,fun P Q hp hq => ?_⟩
  let I := {X : etTrial // X.Admissible A K R τ ζ ε ∧ P X.h X.S.k ∧ Q X.n}
  let U (X : I) := {f | X.val.Fits R ε f}
  let V := {f : ℕ → ℝ | ∀ n, f n ∈ Set.Icc 0 (etBound A K)}
  have hv : IsCompact V := isCompact_pi_infinite fun _ => isCompact_Icc
  have hu (X : I) : IsOpen (U X) := by
    exact (isOpen_lt ((continuous_apply X.val.h).sub
      (continuous_apply (X.val.n+R*X.val.n))) continuous_const).inter
      (isOpen_lt ((continuous_apply X.val.n).sub (continuous_apply (X.val.n+R*X.val.n))) continuous_const)
  have hc : V ⊆ ⋃ X : I, U X := by
    intro f hf
    have hf' (i : ℕ) := (hf i).1
    obtain ⟨h,hh,_,_,hh'⟩ := et_inf_mul f hf' hε (k:=1) (by decide) 0
    obtain ⟨B,hB⟩ := eventually_atTop.1 he
    obtain ⟨k,hk,hk',hP⟩ := hp h hh ((B+1)*h) (by positivity)
    have hbk : B ≤ k := (Nat.le_succ B).trans
      ((Nat.le_mul_of_pos_right _ hh).trans (Nat.le_of_dvd hk hk'))
    obtain ⟨S,hS,hS',η,hη,hη'⟩ := hB k hbk
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hη'.and hq)
    obtain ⟨n,hn,hn',hkn,hn''⟩ := et_inf_mul f hf' hη hk N
    have hpos : 0 < S.k := hS.symm ▸ hk
    have hdiv : h ∣ S.k := hS.symm ▸ (dvd_mul_left h (B+1)).trans hk'
    have hdiv' : S.k ∣ n := hS.symm ▸ hkn
    let X : etTrial := ⟨S,h,n,η⟩
    have hx : X.Admissible A K R τ ζ ε :=
      ⟨hh,hpos,hn,hdiv,hdiv',hS.symm ▸ hS',(hN n hn').1⟩
    have hy : P h S.k := hS.symm ▸ hP
    refine Set.mem_iUnion.mpr ⟨⟨X,hx,hy,(hN n hn').2⟩,?_⟩
    exact ⟨hh' _ (by omega : 0 < n+R*n) (Nat.zero_le _) (one_dvd _),
      hn'' _ (by omega : 0 < n+R*n) (by omega : N ≤ n+R*n) (dvd_add hkn (hkn.trans (dvd_mul_left _ _)))⟩
  obtain ⟨T,hT⟩ := hv.elim_finite_subcover U hu hc
  refine ⟨T.image Subtype.val,?_,?_⟩
  · intro X hX
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    exact x.property
  · intro f hf
    obtain ⟨x,hx,hx'⟩ := Set.mem_iUnion₂.mp (hT hf)
    exact ⟨_,mem_image_of_mem _ hx,hx'⟩

end ETCompact

section ETCode
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K L n m t J : ℕ}

noncomputable def etWindow (L n m : ℕ) (C : ℕ → Ω → Bool) (t : ℕ) (x : Ω) : Bool :=
  decide (t+(n+m) ≤ L ∧ ∃ i < n, C (t+i) x = true)

noncomputable def etRecent (C : ℕ → Ω → Bool) (a h : ℕ) (x : Ω) : Bool :=
  decide (∃ i : ℕ, i < a ∧ a ≤ i+h ∧ C i x = true)

omit [Fintype Ω] in
lemma et_recent_longer (C : ℕ → Ω → Bool) : etLonger (etRecent C) := by
  intro a h k hhk x hx
  simp only [etRecent,decide_eq_true_eq] at hx ⊢
  obtain ⟨i,hi,hi',he⟩ := hx
  exact ⟨i,hi,by omega,he⟩

omit [Fintype Ω] in
lemma et_recent_window (L n m : ℕ) (C : ℕ → Ω → Bool) (t i : ℕ) (hi : i < m)
    (x : Ω) (hx : etWindow L n m C t x = true) :
    t+n+i < L ∧ etRecent C (t+n+i) (n+m) x = true := by
  simp only [etWindow,etRecent,decide_eq_true_eq] at hx ⊢
  obtain ⟨hl,j,hj,hj'⟩ := hx
  exact ⟨by omega,t+j,by omega,by omega,hj'⟩

def epDig.etReads (E : epDig A 1) (W : ℕ → Ω → A) (C : ℕ → Ω → Bool)
    (K J t n m : ℕ) :=
  ∀ x y, epWin C 0 t x = epWin C 0 t y →
    ((2:ℕ):ℝ)^n * ‖E.image 2 W t n x - E.image 2 W t n y‖ ≤ ((24*K:ℕ):ℝ) ∧
    (epCell 2 (n+m) (E.image 2 W t n x) = epCell 2 (n+m) (E.image 2 W t n y) →
      epWin C t (n-J) x = epWin C t (n-J) y)

variable (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A) (C : ℕ → Ω → Bool)

lemma epLaw.et_code_aux (hp : p.mass = 1) (h : t+(n+m) ≤ L) :
    p.winG C t n ≤ (p.slice (etWindow L n m C t) true).Hc (epWin C t n) (epWin C 0 t) +
      Real.log 2 := by
  rw [← one_mul (Real.log 2),← hp]
  apply p.et_flag_Hc
  intro x y hx hy _
  have hx' := ((p.slice_pos _ _ _).mp hx).1
  have hy' := ((p.slice_pos _ _ _).mp hy).1
  simp only [etWindow,decide_eq_false_iff_not,h,true_and,not_exists,not_and,Bool.not_eq_true] at hx' hy'
  exact epWin_eq.mpr fun i hi => (hx' i hi).trans (hy' i hi).symm

lemma epDig.et_reads_gain (hp : p.mass = 1) (h : t+(n+m) ≤ L)
    (he : E.etReads W C K J t n m) :
    p.winG C t n ≤ E.etGain (p.slice (etWindow L n m C t) true) W t n m +
      (epGeoCost 1 K + J * Real.log 2 + Real.log 2) := by
  let q := p.slice (etWindow L n m C t) true
  let P := epWin C 0 t
  let U := epWin C t n
  let X := E.image 2 W t n
  let Z := epCell 2 (n+m) ∘ X
  let Y := epCell 2 n ∘ X
  have hm : q.mass ≤ 1 := (p.atom_le_mass _ _).trans_eq hp
  have hb : q.Hc Y P ≤ epGeoCost 1 K := by
    have hh := q.Hc_cell_le X P (fun x y _ _ h => (he x y h).1)
    have h₁ : q.Hc Y P ≤ q.mass * epGeoCost 1 K := by
      simpa only [Y,epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using hh
    exact h₁.trans (mul_le_of_le_one_left (epGeoCost_nn _ _) hm)
  have hc : q.Hc U (epJoint P Z) ≤ J * Real.log 2 := by
    let V := epWin C (t+(n-J)) J
    have hr : q.Ref (epJoint (epJoint P Z) V) U := by
      intro x y _ _ hx
      have h₁ := (he x y (congrArg Prod.fst (congrArg Prod.fst hx))).2
        (congrArg Prod.snd (congrArg Prod.fst hx))
      have h₂ : epWin C (t+(n-J)) J x = epWin C (t+(n-J)) J y := congrArg Prod.snd hx
      rw [epWin_eq] at h₁ h₂
      refine epWin_eq.mpr fun i hi => ?_
      rcases lt_or_ge i (n-J) with hh|hh
      · exact h₁ i hh
      rw [show t+i = t+(n-J)+(i-(n-J)) by omega]
      exact h₂ _ (by omega)
    apply (q.Hc_le_of_ref hr).trans
    apply (q.Hc_le_H _ _).trans
    have hh := q.H_le_fintype V
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_of_le_one_left
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) hm)
  have hd : q.Hc Z Y = E.etGain q W t n m :=
    q.Hc_of_ref_eq Z Y (q.ref_cell _ (by decide : 0 < 2) (Nat.le_add_right _ _))
  apply (p.et_code_aux C hp h).trans
  change q.Hc U P + _ ≤ E.etGain q W t n m + _
  linarith only [hb,hc,hd,q.et_Hc_chain U Z P,q.Hc_le_change Z P Y]

lemma epLaw.et_code_sum (hp : p.mass = 1) (L n : ℕ) :
    n*(p.winH C 0 L - n*Real.log 2) ≤ ∑ t ∈ range L, p.winG C t n := by
  simp only [winG_eq]
  rw [ep_sum_diff (p.winH C 0)]
  have hh (i : ℕ) (hi : i ∈ range n) :
      p.winH C 0 L - n*Real.log 2 ≤ p.winH C 0 (L+i) - p.winH C 0 i := by
    have he := p.winH_le C hp 0 i
    simp only [Fintype.card_bool,Nat.cast_ofNat] at he
    exact sub_le_sub (p.H_le_of_ref (epWin_ref p C le_rfl (by omega)))
      (he.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le)
        (Real.log_nonneg (by norm_num))))
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum hh

end ETCode

section ETRecover
open Finset
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] {K L n m t J s : ℕ}

noncomputable def etSignal (s : ℕ) := Real.log 2 / (4*s)

lemma etSignal_pos (hs : 1 ≤ s) : 0 < etSignal s :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

lemma epLaw.et_code_large [Nonempty Ω] (C : ℕ → Ω → Bool) (hs : 1 ≤ s)
    (hi : Function.Injective (epWin C 0 L)) (hc : 2^L ≤ (Fintype.card Ω)^s) :
    4*etSignal s*L ≤ (epUniform Ω).winH C 0 L := by
  rw [winH,epLaw.H_uniform_inj _ hi]
  have hh : (2:ℝ)^L ≤ (Fintype.card Ω:ℝ)^s := by exact_mod_cast hc
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Real.log_pow] at he
  unfold etSignal
  have hs' : 0 < (s:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hs'
  exact (show (s:ℝ)*(4*(Real.log 2/(4*s))*L) = L * Real.log 2 by field_simp).le.trans he

variable (E : epDig A 1) (p : epLaw Ω) (W : ℕ → Ω → A) (C : ℕ → Ω → Bool)

lemma epDig.et_recover (hp : p.mass = 1) {τ : ℝ} (hc : 4*τ*L ≤ p.winH C 0 L)
    (hn : epGeoCost 1 K + J * Real.log 2 + Real.log 2 ≤ τ*n)
    (hL : n * Real.log 2 ≤ τ*L) (U : Finset ℕ) (hu : U.card * Real.log 2 ≤ τ*L)
    (hr : ∀ t < L, t ∉ U → t+(n+m) ≤ L ∧ E.etReads W C K J t n m) :
    τ*n*L ≤ ∑ t ∈ range L, E.etGain (p.slice (etWindow L n m C t) true) W t n m := by
  let G (t : ℕ) := E.etGain (p.slice (etWindow L n m C t) true) W t n m
  let b := epGeoCost 1 K + J * Real.log 2 + Real.log 2
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  have hb : 0 ≤ b := by have := epGeoCost_nn 1 K; unfold b; positivity
  have hh (t : ℕ) (ht : t ∈ range L) :
      p.winG C t n ≤ G t + b + if t ∈ U then n * Real.log 2 else 0 := by
    by_cases h : t ∈ U
    · have h₁ := (p.winG_le C t n).trans (p.winH_le C hp t n)
      rw [Fintype.card_bool,Nat.cast_ofNat] at h₁
      rw [ite_eq_left h]
      exact h₁.trans (le_add_of_nonneg_left (add_nonneg (E.etGain_nn _ _ _ _ _) hb))
    · rw [ite_eq_right h,add_zero]
      exact E.et_reads_gain p W C hp (hr _ (mem_range.mp ht) h).1 (hr _ (mem_range.mp ht) h).2
  have he := (p.et_code_sum C hp L n).trans (sum_le_sum hh)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul] at he
  have hu' : (((range L).filter (fun t => t ∈ U)).card:ℝ)*Real.log 2 ≤ τ*L :=
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (fun _ hx => (mem_filter.mp hx).2))) hl).trans hu
  change τ*n*L ≤ ∑ t ∈ range L, G t
  change b ≤ τ*n at hn
  linarith only [he,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) L),
    mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) n)]

end ETRecover

section ETExclude
open Finset Filter
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A] {K L n h k J s R : ℕ}

def epDig.etShort (E : epDig A 1) (W : ℕ → Ω → A) (C : ℕ → Ω → Bool)
    (L h k : ℕ) (ζ ε : ℝ) :=
  ∃ B : Finset ℕ, (B.card:ℝ) ≤ ε*L ∧ ∀ a < L, a ∉ B →
    ∃ V : Finset (epZ 1), (V.card:ℝ) ≤ Real.exp (k*Real.log 2 - ζ*k) ∧
      ∀ x, etRecent C a h x = true → E.etZ W a k x ∈ V

def epDig.etFine (E : epDig A 1) (W : ℕ → Ω → A) (C : ℕ → Ω → Bool)
    (K J L R s n : ℕ) :=
  ∃ U : Finset ℕ, U.card * Real.log 2 ≤ etSignal s*L ∧
    ∀ t < L, t ∉ U → t+(n+R*n) ≤ L ∧ E.etReads W C K J t n (R*n)

variable (E : epDig A 1) (W : ℕ → Ω → A) (C : ℕ → Ω → Bool)
  {ζ ε : ℝ} {X : etTrial}

omit [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A] in
lemma epDig.et_short_list {S : epStep 2 0} (hs : S.gap + Real.log 2 + epGeoCost 1 K ≤ ζ*S.k)
    (hl : E.etShort W C L h S.k ζ ε) :
    ∃ (g : ℕ → Ω → Bool) (B : Finset ℕ), (B.card:ℝ) ≤ ε*L ∧
      (∀ a < L, a ∉ B → ∀ x, etRecent C a h x = true → g a x = true) ∧
      ∀ a, E.etList W K a S (g a) := by
  obtain ⟨B,hB,hB'⟩ := hl
  let g (a : ℕ) := if a < L ∧ a ∉ B then etRecent C a h else fun _ => false
  refine ⟨g,B,hB,fun a ha hb x hx => by simpa [g,ha,hb] using hx,fun a => ?_⟩
  by_cases hh : a < L ∧ a ∉ B
  · obtain ⟨V,hV,hV'⟩ := hB' _ hh.1 hh.2
    exact ⟨V,hV.trans (Real.exp_le_exp.mpr (by linarith only [hs])),by simpa only [g,ite_eq_left hh] using hV'⟩
  exact ⟨∅,by rw [card_empty,Nat.cast_zero]; positivity,by simp [g,hh]⟩

lemma epDig.et_refute (hK : 1 ≤ K) (hR : 0 < R) (hs : 1 ≤ s) (hL : 0 < L)
    (hc : 2^L ≤ (Fintype.card Ω)^s) (hi : Function.Injective (epWin C 0 L))
    (he : E.Bounded K) (hz : epPadded W L)
    (hx : X.Admissible A K R (etSignal s) ζ ε)
    (hfit : X.Fits R ε (E.etRate (epUniform Ω) W (etRecent C) K L))
    (hn : epGeoCost 1 K + J * Real.log 2 + Real.log 2 ≤ etSignal s*X.n)
    (hN : X.n * Real.log 2 ≤ etSignal s*L)
    (hl : E.etShort W C L X.h X.S.k ζ ε)
    (hf : E.etFine W C K J L R s X.n) : False := by
  obtain ⟨_,_,hn',hd,hd',hh,hw⟩ := hx
  obtain ⟨g,B,hB,hB',hg⟩ := E.et_short_list W C hh hl
  obtain ⟨U,hU,hU'⟩ := hf
  have hp := epLaw.mass_uniform Ω
  have ha := E.et_recover _ W C hp (epLaw.et_code_large C hs hi hc) hn hN U hU hU'
  exact E.et_impossible _ W hp hK he hz hL (et_recent_longer C) hn' hR hd hd' hw
    hfit.1 hfit.2 _ g B hB (et_recent_window L X.n (R*X.n) C) hB' hg ha

end ETExclude

section ETLeafWord
open Finset Filter

abbrev etABC (D : Finset ℕ) := ↥D.powerset
def etSize (D : Finset ℕ) := 2*D.card+1
def etShell (D : Finset ℕ) (u t : ℕ) := epqShell D (u-(t+1)) (u-t)
def etPart (D : Finset ℕ) (u t : ℕ) (a : etABC D) :=
  (etShell D u t).filter fun p => p.1 ∈ a.val

noncomputable def etArray (D : Finset ℕ) (u : ℕ) : epDig (etABC D) 1 :=
  ⟨fun _ _ => 1,fun _ _ => zero_le_one,
    fun t a _ => (epWeight (etPart D u t a):ℝ) / 2^(u-t)⟩

def etCode {S : Finset epjWord} (u : ℕ) (t : ℕ) (x : S) :=
  decide (u-t ∈ x.val.1)

def etLetters {S : Finset epjWord} (D : Finset ℕ) (u : ℕ) (t : ℕ) (x : S) : etABC D :=
  ⟨D ∩ (x.val.2 ∩ etShell D u t).image Prod.fst,mem_powerset.mpr inter_subset_left⟩

variable {D : Finset ℕ} {u t i n j : ℕ} {S : Finset epjWord}

lemma et_shell_unique (hd : ∀ d ∈ D, 3 ≤ d) {x y : epLabel}
    (hx : x ∈ etShell D u t) (hy : y ∈ etShell D u t) (he : x.1 = y.1) :
    x = y := by
  by_cases hu : t < u
  · have hs : etShell D u t = epgBand D (u-(t+1)) := by
      unfold etShell epqShell epgBand
      rw [show u-(t+1)+1 = u-t by omega]
    rw [hs] at hx hy
    obtain ⟨d,a⟩ := x
    obtain ⟨e,b⟩ := y
    change d = e at he
    subst e
    obtain ⟨hx,hx₁,hx₂⟩ := (epg_band hd).mp hx
    obtain ⟨_,hy₁,hy₂⟩ := (epg_band hd).mp hy
    have hh := hd d hx
    have hv (r s : ℕ) (hl : 2^(u-(t+1)) ≤ d^r) (hr : d^s < 2^(u-(t+1)+1)) : s ≤ r := by
      by_contra! h
      have h₁ : d^(r+1) ≤ d^s := Nat.pow_le_pow_right (by omega) h
      rw [pow_succ] at hr h₁
      exact hr.not_ge ((Nat.mul_le_mul hl (show 2 ≤ d by omega)).trans h₁)
    exact Prod.ext rfl (le_antisymm (hv b a hy₁ hx₂) (hv a b hx₁ hy₂))
  · simp [etShell,epqShell,show u-t=0 by omega,show u-(t+1)=0 by omega] at hx

lemma et_record (hd : ∀ d ∈ D, 3 ≤ d) (u t : ℕ) (x : S) :
    etPart D u t (etLetters D u t x) = x.val.2 ∩ etShell D u t := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    obtain ⟨q,hq,he⟩ := mem_image.mp (mem_inter.mp hq).2
    exact et_shell_unique hd (mem_inter.mp hq).2 hp he ▸ hq
  · intro hp
    have h₁ := (mem_inter.mp hp).2
    have h₂ : p ∈ epgCut D (u-t) := (mem_sdiff.mp h₁).1
    exact mem_filter.mpr ⟨h₁,mem_inter.mpr ⟨epg_cut_all hd _ _ h₂,mem_image_of_mem _ hp⟩⟩

lemma et_array_bound (hd : ∀ d ∈ D, 3 ≤ d) (u : ℕ) :
    (etArray D u).Bounded (etSize D) := by
  constructor
  · intro t a
    have ht : etPart D u t a ⊆ epgCut D (u-t) :=
      (filter_subset _ _).trans sdiff_subset
    have he := (ep_weight_mono ht).trans (epg_cut_up hd (u-t))
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (etSize D:ℝ))).mpr
    intro b
    change ‖(epWeight (etPart D u t a):ℝ) / 2^(u-t)‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    exact_mod_cast he.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · intro t a _
    simp [etArray]

lemma et_letters_padded {H J : ℕ} {p : epjTest} {s : ℤ}
    (h : epjTree D H J i u p s S) : epPadded (etLetters (S:=S) D u) (u-i) := by
  intro t ht x y
  have he (z : S) : z.val.2 ∩ etShell D u t = ∅ := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun a ha ha' => ?_)
    have hx := (epj_hits.mp (h.path _ z.property).2.1).1 ha
    exact (mem_sdiff.mp hx).2 (epg_cut_mono _ (by omega : u-t ≤ i) (mem_sdiff.mp ha').1)
  apply Subtype.ext
  simp only [etLetters,he]

end ETLeafWord

section ETLeafEval
open Finset Filter

def etPiece (D : Finset ℕ) (E : Finset epLabel) (i j : ℕ) := E ∩ epqShell D i j
def etState (D : Finset ℕ) (s : ℤ) (E : Finset epLabel) (j : ℕ) :=
  s - epWeight (epjTop D E j)

variable {D : Finset ℕ} {u t i n j z : ℕ} {S : Finset epjWord} {s : ℤ}

lemma et_piece (D : Finset ℕ) (E : Finset epLabel) (h : i ≤ j) :
    epjTop D E i = epjTop D E j ∪ etPiece D E i j ∧
    Disjoint (epjTop D E j) (etPiece D E i j) := by
  constructor
  · apply Finset.ext
    intro p
    have hh : p ∈ epgCut D i → p ∈ epgCut D j := fun hp => epg_cut_mono _ h hp
    constructor
    · intro hp
      obtain ⟨hl,hr⟩ := mem_sdiff.mp hp
      by_cases hj : p ∈ epgCut D j
      · exact mem_union_right _ (mem_inter.mpr ⟨hl,mem_sdiff.mpr ⟨hj,hr⟩⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hl,hj⟩)
    · intro hp
      rcases mem_union.mp hp with hp|hp
      · obtain ⟨hl,hr⟩ := mem_sdiff.mp hp
        exact mem_sdiff.mpr ⟨hl,mt hh hr⟩
      obtain ⟨hl,hr⟩ := mem_inter.mp hp
      exact mem_sdiff.mpr ⟨hl,(mem_sdiff.mp hr).2⟩
  · exact disjoint_left.mpr fun _ hp h => (mem_sdiff.mp hp).2 (mem_sdiff.mp (mem_inter.mp h).2).1

lemma et_weight (D : Finset ℕ) (E : Finset epLabel) (h : i ≤ j) :
    epWeight (epjTop D E i) = epWeight (epjTop D E j) + epWeight (etPiece D E i j) := by
  rw [(et_piece D E h).1,epb_weight_union (et_piece D E h).2]

lemma et_state_eq (D : Finset ℕ) (s : ℤ) (E : Finset epLabel) (h : i ≤ j) :
    etState D s E i = etState D s E j - epWeight (etPiece D E i j) := by
  unfold etState
  rw [et_weight D E h,Nat.cast_add,sub_sub]

lemma et_weight_join (D : Finset ℕ) (E : Finset epLabel) (hz : z ≤ i) (hi : i ≤ j) :
    epWeight (etPiece D E z j) = epWeight (etPiece D E i j) + epWeight (etPiece D E z i) := by
  have := et_weight D E hz
  have := et_weight D E hi
  have := et_weight D E (hz.trans hi)
  omega

lemma et_eval (hd : ∀ d ∈ D, 3 ≤ d) (ht : t+n ≤ u) (x : S) (v : Fin 1) :
    (etArray D u).image 2 (etLetters D u) t n x v =
      (epWeight (etPiece D x.val.2 (u-(t+n)) (u-t)):ℝ) / 2^(u-t) := by
  induction n with
  | zero =>
    simp [epDig.image,epDig.out,etPiece,epqShell,epWeight]
  | succ n ih =>
    rw [epDig.image_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ih (by omega)]
    have he (j : ℕ) : (etArray D u).image 2 (etLetters D u) j 1 x v =
        (epWeight (x.val.2 ∩ etShell D u j):ℝ) / 2^(u-j) := by
      simp only [epDig.image,epDig.out,Fin.sum_univ_one,Fin.val_zero,Nat.add_zero,epWin,
        pow_zero,inv_one,one_smul]
      change (epWeight (etPart D u j (etLetters D u j x)):ℝ) / _ = _
      rw [et_record hd]
    rw [he,et_weight_join D x.val.2 (by omega : u-(t+(n+1)) ≤ u-(t+n))
        (by omega : u-(t+n) ≤ u-t),Nat.cast_add]
    have hh : (2:ℝ)^(u-t) = 2^n * 2^(u-(t+n)) := by
      rw [← pow_add,show n+(u-(t+n)) = u-t by omega]
    simp only [hh,Nat.cast_ofNat,etPiece,etShell,Nat.add_assoc]
    field_simp
    <;> ring

lemma et_cell_eval (hd : ∀ d ∈ D, 3 ≤ d) (ht : t+n ≤ u) (x : S) (v : Fin 1) :
    (etArray D u).etZ (etLetters D u) t n x v =
      (((epWeight (etPiece D x.val.2 (u-(t+n)) (u-t))) / 2^(u-(t+n)) : ℕ) : ℤ) := by
  rw [epDig.etZ,Function.comp_apply,epCell_apply,et_eval hd ht]
  have hh : (2:ℝ)^(u-t) = 2^n * 2^(u-(t+n)) := by
    rw [← pow_add,show n+(u-(t+n)) = u-t by omega]
  rw [hh,Nat.cast_ofNat,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  have he (a b : ℕ) : ⌊(a:ℝ) / b⌋ = ((a/b:ℕ):ℤ) := by
    rw [Int.floor_div_natCast,Int.floor_natCast]
    exact (Int.natCast_ediv _ _).symm
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using he
    (epWeight (etPiece D x.val.2 (u-(t+n)) (u-t))) (2^(u-(t+n)))

end ETLeafEval

section ETLeafCode
open Finset Filter

variable {D : Finset ℕ} {u t i n j z H J : ℕ} {S : Finset epjWord} {s : ℤ}
    {p : epjTest} {x y : S}

lemma epjTree.et_prior (h : epjTree D H J i u p s S) (ht : t ≤ u)
    (he : epWin (etCode u) 0 t x = epWin (etCode u) 0 t y) :
    epjPrior x.val.1 y.val.1 (u-t) := by
  intro k hk
  by_cases hu : k ≤ u
  · have hh := epWin_eq.mp he (u-k) (by omega)
    simp only [etCode,Nat.zero_add,Nat.sub_sub_self hu,decide_eq_decide] at hh
    exact hh
  · exact iff_of_false (fun hx => hu (mem_Ioc.mp ((h.path _ x.property).1 hx)).2)
      (fun hy => hu (mem_Ioc.mp ((h.path _ y.property).1 hy)).2)

lemma epjTree.et_code_inj (h : epjTree D H J i u p s S) (hi : i ≤ u) :
    Function.Injective (epWin (etCode u) 0 (u-i) (Ω:=↥S)) := by
  intro x y he
  have hh := h.et_prior (Nat.sub_le _ _) he
  rw [Nat.sub_sub_self hi] at hh
  have hv := (h.pair _ x.property _ y.property i le_rfl hh).1
  have hu (x : S) : epjTop D x.val.2 i = x.val.2 := by
    exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ hp =>
      (mem_sdiff.mp ((epj_hits.mp (h.path _ x.property).2.1).1 hp)).2)
  rw [hu x,hu y] at hv
  refine Subtype.ext (Prod.ext (Finset.ext fun j => ?_) hv)
  rcases le_or_gt j i with hj|hj
  · exact iff_of_false (fun hx => hj.not_gt (mem_Ioc.mp ((h.path _ x.property).1 hx)).1)
      (fun hy => hj.not_gt (mem_Ioc.mp ((h.path _ y.property).1 hy)).1)
  exact hh j hj

lemma epjTree.et_decode (h : epjTree D H J i u p s S) (hi : i ≤ z)
    (hv : ∀ b ∈ D.image epwRoot, epwClass (epjTop D x.val.2 z) b =
      epwClass (epjTop D y.val.2 z) b) :
    ∀ j, z+J ≤ j → (j ∈ x.val.1 ↔ j ∈ y.val.1) := by
  let V := (Icc (z+J) u).filter fun j => ¬(j ∈ x.val.1 ↔ j ∈ y.val.1)
  have he (j : ℕ) (hj : z+J ≤ j) (h' : ¬(j ∈ x.val.1 ↔ j ∈ y.val.1)) : j ∈ V := by
    have hu : j ≤ u := by
      by_contra hn
      exact h' (iff_of_false (fun hx => hn (mem_Ioc.mp ((h.path _ x.property).1 hx)).2)
        (fun hy => hn (mem_Ioc.mp ((h.path _ y.property).1 hy)).2))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hu⟩,h'⟩
  intro j hj
  by_contra hh
  have hm : V.Nonempty := ⟨j,he j hj hh⟩
  let k := V.max' hm
  obtain ⟨hk,hk'⟩ := mem_filter.mp (V.max'_mem hm)
  have h₁ : z+J ≤ k := (mem_Icc.mp hk).1
  have h₂ : epjPrior x.val.1 y.val.1 k := by
    intro l hl
    by_contra h'
    exact hl.not_ge (le_max' _ _ (he l (by omega) h'))
  apply hk'
  constructor
  · intro hx
    by_contra hy
    obtain ⟨b,hb,hb'⟩ := (h.pair _ x.property _ y.property k (by omega) h₂).2 hx hy z hi h₁
    exact hb' (hv b hb)
  intro hy
  by_contra hx
  obtain ⟨b,hb,hb'⟩ := (h.pair _ y.property _ x.property k (by omega)
    (fun l hl => (h₂ l hl).symm)).2 hy hx z hi h₁
  exact hb' (hv b hb).symm

lemma epjTree.et_decode_win (h : epjTree D H J i u p s S) (hi : t+n ≤ u-i) (hu : i ≤ u)
    (hp : epjPrior x.val.1 y.val.1 (u-t))
    (hv : ∀ b ∈ D.image epwRoot, epwClass (etPiece D x.val.2 (u-(t+n)) (u-t)) b =
      epwClass (etPiece D y.val.2 (u-(t+n)) (u-t)) b) :
    epWin (etCode u) t (n-J) x = epWin (etCode u) t (n-J) y := by
  have he := (h.pair _ x.property _ y.property (u-t) (by omega) hp).1
  have h₁ (b : ℕ) (hb : b ∈ D.image epwRoot) :
      epwClass (epjTop D x.val.2 (u-(t+n))) b = epwClass (epjTop D y.val.2 (u-(t+n))) b := by
    have hi' : u-(t+n) ≤ u-t := by omega
    rw [(et_piece D _ hi').1,(et_piece D y.val.2 hi').1,epb_class_union (et_piece D _ hi').2,
      epb_class_union (et_piece D _ hi').2,he,hv b hb]
  refine epWin_eq.mpr fun k hk => ?_
  simp only [etCode,decide_eq_decide]
  exact h.et_decode (by omega) h₁ _ (by omega)

end ETLeafCode

section ETLeafState
open Finset Filter

variable {D : Finset ℕ} {u t i n j z H J : ℕ} {S : Finset epjWord} {s : ℤ}
    {p : epjTest} {x y : S}

lemma epjTree.et_central (h : epjTree D H J i u p s S) (hj : i ≤ j) (x : S) :
    epkCentral (epgCut D j) 0 (etState D s x.val.2 j) := by
  obtain ⟨hl,hr⟩ := epj_hits.mp (h.path _ x.property).2.1
  have he : epjTop D x.val.2 i = x.val.2 :=
    sdiff_eq_self_of_disjoint (disjoint_left.mpr fun _ hp => (mem_sdiff.mp (hl hp)).2)
  have hc : epkCentral (epgCut D i) 0 (etState D s x.val.2 i) := by
    rw [etState,he]
    exact epk_trim_zero hr
  rw [et_state_eq D s _ hj] at hc
  have hm := ep_weight_mono (show etPiece D x.val.2 i j ⊆ epgCut D j \ epgCut D i from
    inter_subset_right)
  have := epg_cast_sub (epg_cut_mono D hj)
  unfold epkCentral at hc ⊢
  omega

lemma epjTree.et_bounds (h : epjTree D H J i u p s S) (hd : ∀ d ∈ D, 3 ≤ d)
    (hj : i ≤ j) (x : S) :
    0 ≤ etState D s x.val.2 j ∧ (etState D s x.val.2 j).toNat ≤ 2*D.card*2^j := by
  have := h.et_central hj x
  have := epg_cut_up hd j
  unfold epkCentral at *
  omega

lemma epjTree.et_diameter (h : epjTree D H J i u p s S) (hd : ∀ d ∈ D, 3 ≤ d)
    (hz : i ≤ z) (hj : z ≤ j) (hp : epjPrior x.val.1 y.val.1 j) :
    |(epWeight (etPiece D x.val.2 z j):ℝ) - epWeight (etPiece D y.val.2 z j)| ≤
      ((24*etSize D:ℕ):ℝ)*2^z := by
  have hu := (h.pair _ x.property _ y.property _ (hz.trans hj) hp).1
  have he : etState D s x.val.2 j = etState D s y.val.2 j := by rw [etState,etState,hu]
  have hc := h.et_bounds hd hz x
  have hc' := h.et_bounds hd hz y
  have hm := Nat.mul_le_mul_right (2^z) (show 2*D.card ≤ 24*etSize D by unfold etSize; omega)
  rw [et_state_eq D s _ hj] at hc hc'
  rw [he] at hc
  have ha :
      |(epWeight (etPiece D x.val.2 z j):ℤ) - epWeight (etPiece D y.val.2 z j)| ≤
        ((24*etSize D*2^z:ℕ):ℤ) := by rw [abs_le]; omega
  exact_mod_cast ha

end ETLeafState

section ETLeafRead
open Finset Filter

def etSeparated (D : Finset ℕ) (R n j : ℕ) :=
  ∀ E ⊆ epqShell D (j-n) j, ∀ F ⊆ epqShell D (j-n) j,
    (2:ℝ)^(n+R*n) * |(epWeight E:ℝ) - epWeight F| < 2^j →
    ∀ b ∈ D.image epwRoot, epwClass E b = epwClass F b

def etFineAll (D : Finset ℕ) :=
  ∀ δ : ℝ, 0 < δ → ∃ R : ℕ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
    ∀ i : ℕ, ∃ U : Finset ℕ, (U.card:ℝ) ≤ δ*L ∧
      ∀ t < L, t ∉ U → t+(n+R*n) ≤ L ∧ etSeparated D R n (i+L-t)

variable {D : Finset ℕ} {u t i n j z H J R L : ℕ} {S : Finset epjWord} {s : ℤ}
    {p : epjTest}

lemma et_norm (hd : ∀ d ∈ D, 3 ≤ d) (ht : t+n ≤ u) (x y : S) :
    ‖(etArray D u).image 2 (etLetters D u) t n x -
     (etArray D u).image 2 (etLetters D u) t n y‖ =
    |(epWeight (etPiece D x.val.2 (u-(t+n)) (u-t)):ℝ) -
        epWeight (etPiece D y.val.2 (u-(t+n)) (u-t))| / 2^(u-t) := by
  let X := (etArray D u).image 2 (etLetters D u) t n x -
     (etArray D u).image 2 (etLetters D u) t n y
  have he : ‖X‖ = ‖X 0‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a =>
      by rw [Subsingleton.elim a (0 : Fin 1)]) (norm_le_pi_norm X _)
  rw [he]
  unfold X
  rw [Pi.sub_apply,et_eval hd ht,et_eval hd ht,← sub_div,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < (2:ℝ)^(u-t))]

lemma epjTree.et_reads (h : epjTree D H J i u p s S) (hd : ∀ d ∈ D, 3 ≤ d)
    (hu : i ≤ u) (ht : t+n ≤ u-i) (hs : etSeparated D R n (u-t)) :
    (etArray D u).etReads (etLetters (S:=S) D u) (etCode u) (etSize D) J t n (R*n) := by
  intro x y he
  have hp := h.et_prior (by omega) he
  constructor
  · rw [et_norm hd (by omega),Nat.cast_ofNat,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hh := h.et_diameter hd (by omega : i ≤ u-(t+n)) (by omega : u-(t+n) ≤ u-t) hp
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq
    rw [mul_left_comm,← pow_add,show n+(u-(t+n))=u-t by omega]
  intro hx
  have hh := epCell_close hx
  rw [et_norm hd (by omega),Nat.cast_ofNat,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hh
  apply h.et_decode_win ht hu hp
  have hs' : u-t-n = u-(t+n) := Nat.sub_sub _ _ _
  unfold etSeparated at hs
  rw [hs'] at hs
  exact hs _ inter_subset_right _ inter_subset_right hh

lemma epjTree.et_fine (h : epjTree D H J i (i+L) p s S) (hd : ∀ d ∈ D, 3 ≤ d)
    {r : ℕ} (_hr : 1 ≤ r)
    (he : ∃ U : Finset ℕ, (U.card:ℝ) ≤ (etSignal r/Real.log 2)*L ∧
      ∀ t < L, t ∉ U → t+(n+R*n) ≤ L ∧ etSeparated D R n (i+L-t)) :
    (etArray D (i+L)).etFine (etLetters (S:=S) D (i+L)) (etCode (i+L))
      (etSize D) J L R r n := by
  obtain ⟨U,hU,hU'⟩ := he
  rw [div_mul_eq_mul_div,le_div_iff₀ (Real.log_pos (by norm_num))] at hU
  refine ⟨U,hU,fun t ht ht' => ?_⟩
  obtain ⟨h₁,h₂⟩ := hU' t ht ht'
  exact ⟨h₁,h.et_reads hd (by omega) (by omega) h₂⟩

end ETLeafRead

section ETLeafPoor
open Finset Filter

def etListsAt (D : Finset ℕ) (w : epgWeight) (G : ℕ) (q ζ : ℝ) (k d j : ℕ) :=
  ∃ V : Finset ℕ, (V.card:ℝ) ≤ Real.exp (k*Real.log 2 - ζ*k) ∧
    ∀ x : ℤ, epkCentral (epgCut D j) 0 x → (2*q)^d * epqSuccess D w G (j-d) j x < 1 →
      x.toNat / 2^(j-k) ∈ V

def etListed (D : Finset ℕ) (w : epgWeight) (G : ℕ) (q ζ ε : ℝ) (k d L : ℕ) :=
  ∀ i : ℕ, ∃ B : Finset ℕ, (B.card:ℝ) ≤ ε*L ∧
    ∀ a < L, a ∉ B → a+k ≤ L ∧ etListsAt D w G q ζ k d (i+L-a)

def etBadLists (D : Finset ℕ) (w : epgWeight) :=
  ∀ G : ℕ, 3 ≤ G → ∀ q : ℝ, 1 < q →
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, 0 < b →
      ∃ k d : ℕ, b ≤ d ∧ d ≤ k ∧ b ∣ k ∧
        ∀ᶠ L : ℕ in atTop, etListed D w G q ζ ε k d L

variable {D : Finset ℕ} {u t i n j z G J R L m M d h a : ℕ} {S : Finset epjWord} {s : ℤ}
    {w : epgWeight} {q r K : ℝ}

lemma et_poor_child (hk : epjControl D w K) (hr : 1 < r) (hq : r < q)
    (hc : K^h ≤ (q/r)^d) (hd : m ≤ d) (hm : h+d ≤ M)
    (hi : j ≤ u) (hu : u ≤ j+h) {x : ℤ}
    (hp : epjPoor D w G q m M u x) (F : Finset epLabel) (hf : F ⊆ epqShell D j u) :
    (2*r)^d * epqSuccess D w G (j-d) j (x - epWeight F) < 1 := by
  let e := u-j
  have he : e ≤ h := by unfold e; omega
  have hP := hp (e+d) (by omega) (by omega)
  rw [show u-(e+d)=j-d by unfold e; omega] at hP
  have hr' : 0 < r := by linarith
  have hh : 1 ≤ 2*q := by linarith
  have hc' : (2*r)^d * K^e ≤ (2*q)^(e+d) := by
    calc
      _ ≤ (2*r)^d * (q/r)^d := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hk.one he).trans hc) (by positivity)
      _ = (2*q)^d := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ _ := pow_le_pow_right₀ hh (by omega)
  refine lt_of_le_of_lt ?_ hP
  refine (mul_le_mul_of_nonneg_left (hk.force (Nat.sub_le j d) hi x F hf)
    (by positivity : 0 ≤ (2*r)^d)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc' (hk.nn _ _ _ _)

lemma epjTree.et_poor_recent (H : epjTree D G J i u (epjPoor D w G q m M) s S)
    (hk : epjControl D w K) (hr : 1 < r) (hq : r < q)
    (hc : K^h ≤ (q/r)^d) (hd : m ≤ d) (hm : h+d ≤ M)
    (x : S) (hx : etRecent (etCode u) a h x = true) :
    (2*r)^d * epqSuccess D w G (u-a-d) (u-a) (etState D s x.val.2 (u-a)) < 1 := by
  simp only [etRecent,decide_eq_true_eq,etCode] at hx
  obtain ⟨b,hb,hb',hb''⟩ := hx
  have hp := (H.path _ x.property).2.2 _ hb''
  rw [et_state_eq D s _ (by omega : u-a ≤ u-b)]
  exact et_poor_child hk hr hq hc hd hm (by omega : u-a ≤ u-b) (by omega) hp _ inter_subset_right

end ETLeafPoor

section ETLeafShort
open Finset Filter

def etExpand (D : Finset ℕ) (V : Finset ℕ) :=
  (V ×ˢ range (etSize D)).image (fun p _ => ((p.1-p.2:ℕ):ℤ) : ℕ × ℕ → epZ 1)

variable {D : Finset ℕ} {u t i n k j z G J R L m M d h a : ℕ} {S : Finset epjWord} {s : ℤ}
    {w : epgWeight} {q r K ζ ε : ℝ} {p : epjTest}

lemma et_expand_size {V : Finset ℕ} (hV : (V.card:ℝ) ≤ Real.exp (k*Real.log 2 - ζ*k))
    (hk : (etSize D:ℝ) ≤ Real.exp (ζ/2*k)) :
    ((etExpand D V).card:ℝ) ≤ Real.exp (k*Real.log 2 - ζ/2*k) := by
  have he : (etExpand D V).card ≤ V.card * etSize D :=
    card_image_le.trans_eq (by rw [card_product,card_range])
  apply (Nat.cast_le.mpr he).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul hV hk (by positivity) (by positivity)).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

lemma epjTree.et_expand_mem (H : epjTree D G J i u p s S) (hd : ∀ d ∈ D, 3 ≤ d)
    (hu : i ≤ u) (ha : a+k ≤ u-i) (x : S) {V : Finset ℕ}
    (hv : (etState D s x.val.2 (u-a)).toNat / 2^(u-a-k) ∈ V) :
    (etArray D u).etZ (etLetters D u) a k x ∈ etExpand D V := by
  let z := u-(a+k)
  let A := (etState D s x.val.2 (u-a)).toNat
  let B := epWeight (etPiece D x.val.2 z (u-a))
  have hr := H.et_bounds hd (by unfold z; omega : i ≤ z) x
  rw [et_state_eq D s _ (by unfold z; omega : z ≤ u-a)] at hr
  have hl : B ≤ A := by unfold A B; omega
  have hh : A ≤ B + 2*D.card*2^z := by unfold A B; omega
  rw [Nat.sub_sub] at hv
  have hl' : B/2^z ≤ A/2^z := Nat.div_le_div_right hl
  have hh' : A/2^z ≤ B/2^z + 2*D.card := by
    exact (Nat.div_le_div_right hh).trans_eq (Nat.add_mul_div_right _ _ (by positivity))
  let p := (A/2^z, A/2^z - B/2^z)
  have he : p.2 < etSize D := by unfold etSize p; dsimp; omega
  refine mem_image.mpr ⟨p,mem_product.mpr ⟨hv,mem_range.mpr he⟩,?_⟩
  funext v
  rw [et_cell_eval hd (by omega)]
  exact congrArg (Nat.cast : ℕ → ℤ) (Nat.sub_sub_self hl')

lemma epjTree.et_short (H : epjTree D G J i (i+L) (epjPoor D w G q m M) s S)
    (hd : ∀ d ∈ D, 3 ≤ d) (hk : epjControl D w K) (hr : 1 < r) (hq : r < q)
    (hc : K^h ≤ (q/r)^d) (hd' : m ≤ d) (hm : h+d ≤ M)
    (hs : (etSize D:ℝ) ≤ Real.exp (ζ/2*k)) (hl : etListed D w G r ζ ε k d L) :
    (etArray D (i+L)).etShort (etLetters (S:=S) D (i+L)) (etCode (i+L)) L h k (ζ/2) ε := by
  obtain ⟨B,hB,hB'⟩ := hl i
  refine ⟨B,hB,fun a ha hb => ?_⟩
  obtain ⟨ha',V,hV,hV'⟩ := hB' a ha hb
  refine ⟨etExpand D V,et_expand_size hV hs,fun x hx =>
    H.et_expand_mem hd (by omega) (by omega) x ?_⟩
  exact hV' _ (H.et_central (by omega) x) (H.et_poor_recent hk hr hq hc hd' hm x hx)

end ETLeafShort
