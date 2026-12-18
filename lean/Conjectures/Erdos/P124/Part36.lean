import Conjectures.Erdos.P124.Part35
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFExtend
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

lemma epf_smooth_dom (hu : 0 < u) (hm : u ≤ M) (x : ZMod M) :
    1 / epfWt (1/u) x ^2 ≤
      ∑ y : ZMod M, (4/u / epfWt (1/u) y ^2) *
        (if epfLen (x-y) ≤ u then 1 else 0) := by
  let p := epfGrid u (1:ZMod M)
  have he := p.E_const (1 / epfWt (1/u) x ^2)
  rw [epfGrid_mass hu,one_mul] at he
  rw [← he]
  unfold epLaw.E
  rw [← Equiv.sum_comp (Equiv.subLeft x) (fun y => (4/u / epfWt (1/u) y ^2) *
    (if epfLen (x-y) ≤ u then 1 else 0))]
  apply sum_le_sum
  intro y _
  simp only [Equiv.subLeft_apply]

  have hw (z : ZMod M) := epf_wt_pos (a:=1/(u:ℝ)) (by positivity) z
  rcases (p.nn y).eq_or_lt with hy|hy
  · rw [← hy,zero_mul]
    exact mul_nonneg (by have := hw (x-y); positivity) (by split <;> norm_num)
  have hl := epf_grid_one_rad hy
  rw [sub_sub_cancel,if_pos hl,mul_one]
  have hw' : epfWt (1/u) (x-y) ≤ epfWt (1/u) x * 2 := by
    refine (epf_wt_sub (by positivity) _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (hw _).le)
    refine (epf_wt_bound (by positivity) hl).trans ?_
    have : (0:ℝ) < u := by positivity
    field_simp
    linarith
  have hp : p.w y ≤ 1/u := by
    rw [epfGrid_unit hm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    split <;> norm_num
  have h₁ := hw x
  have h₂ := hw (x-y)
  refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 1 / epfWt (1/u) x ^2)).trans ?_
  field_simp
  nlinarith [sq_le_sq₀ h₂.le (by positivity) |>.mpr hw']

lemma epfBox.decay {p : epLaw (epfVec ι M)} (hp : epfBox p u A)
    (hu : 0 < u) (hm : u ≤ M) (z : epfVec ι M) :
    p.E (fun x => ∏ i, 1 / epfWt (1/u) ((x-z) i) ^ 2) ≤ 16^Fintype.card ι * A := by
  have hw (y : ZMod M) := epf_wt_pos (a:=1/(u:ℝ)) (by positivity) y
  refine hp.envelope (fun y => 4/u / epfWt (1/u) y ^2)
    (fun y => by have := hw y; positivity) ?_ _ (fun y => by have := hw y; positivity)
    (epf_smooth_dom hu hm) _
  have hx : 1/(u:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hu)
  have hs := epf_sum_decay_sq M (by positivity) hx
  simp_rw [div_eq_mul_one_div ((4:ℝ)/u)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
  field_simp
  norm_num

end EPFExtend

section EPFFejer
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

lemma epf_fejer_lower (hh : 0 < h) (hm : 16*h*U ≤ M) {x : ZMod M}
    (hx : epfLen x ≤ U) : 1/2 ≤ ‖(epfGrid h (1:ZMod M)).fourier x‖ := by
  have he := (epfGrid h (1:ZMod M)).fourier_sub_le (Nat.cast_nonneg h)
    (fun _ hz => epf_grid_one_rad hz) 0 x
  rw [epLaw.fourier_zero,epfGrid_mass hh,zero_sub,epf_len_neg,one_mul,Complex.ofReal_one] at he
  have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have hhh : 8*(h:ℝ)*epfLen x / M ≤ 1/2 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) h)]
  have he' := norm_sub_norm_le (1:ℂ) ((epfGrid h (1:ZMod M)).fourier x)
  rw [norm_one] at he'
  linarith

lemma epf_kernel_lower (hh : 0 < h) (hm : 16*h*U ≤ M) {x : epfVec ι M}
    (hx : epfCube U x) : (1/4:ℝ)^Fintype.card ι ≤ epfKernel h x := by
  rw [← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => ?_)
  have he := epf_fejer_lower hh hm (hx.neg i)
  rw [Pi.neg_apply] at he
  nlinarith

lemma epfBox.kernel {p : epLaw (epfVec ι M)} (hp : epfBox p u A)
    (hu : 0 < u) (hh : 0 < h) (hm : u*h = M) (z : epfVec ι M) :
    p.E (fun x => epfKernel h (x-z)) ≤ 64^Fintype.card ι * A := by
  have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have he : (h:ℝ)/M = 1/u := by
    rw [div_eq_div_iff hM.ne' (by positivity),one_mul,mul_comm]
    exact_mod_cast hm
  have h₁ (x : ZMod M) :
      ‖(epfGrid h 1).fourier (-x)‖^2 ≤ 4 * (1/epfWt (1/u) x ^2) := by
    have hl := epfGrid_neg_decay hh x
    rw [he] at hl
    have hw := epf_wt_pos (a:=1/(u:ℝ)) (by positivity) x
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← mul_pow]
    nlinarith [mul_nonneg (norm_nonneg ((epfGrid h 1).fourier (-x))) hw.le]
  have hm' := (Nat.le_mul_of_pos_right u hh).trans_eq hm
  refine le_trans (b:=p.E fun x => 4^Fintype.card ι *
    ∏ i, 1/epfWt (1/u) ((x-z) i) ^ 2) ?_ ?_
  · apply p.E_mono
    intro x _
    simpa only [epfKernel,prod_mul_distrib,prod_const,card_univ] using
      (prod_le_prod₀ (s:=univ) (fun _ _ => sq_nonneg _) (fun i _ => h₁ ((x-z) i)))
  rw [epLaw.mul_E,show (64:ℝ) = 4*16 by norm_num,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp.decay hu hm' _) (by positivity)

end EPFFejer

section EPFVBound
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

lemma epf_kernel_product (h j : ℕ) (c z : epfVec ι M) :
    (M:ℂ)^Fintype.card ι * (epfTri j ι M).ce (fun t =>
      ((epfTri h ι M).w (t+c):ℂ) * epfWave z (t+c)) =
    ∑ y : epfVec ι M, (epfKernel h y:ℂ) *
       ((epfKernel j (z-y):ℂ) * epfWave (z-y) c) := by
  rw [← epLaw.mul_ce]
  have he (t : epfVec ι M) :
      (M:ℂ)^Fintype.card ι * (((epfTri h ι M).w (t+c):ℂ) * epfWave z (t+c)) =
      ∑ y : epfVec ι M, (epfKernel h y:ℂ) *
        (epfWave t (z-y) * epfWave (z-y) c) := by
    rw [epf_tri_dual,← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (NeZero.ne M))),sum_mul]
    apply sum_congr rfl
    intro y _
    rw [mul_assoc,← epf_wave_add,add_comm (-y),← sub_eq_add_neg,epf_wave_add_right,
       epf_wave_comm (z-y) t]
  simp_rw [he]
  rw [epLaw.ce_sum]
  simp_rw [epLaw.mul_ce,epLaw.ce_mul]
  exact sum_congr rfl fun y _ => by rw [← epf_tri_vhat j (z-y)]; rfl

lemma epf_chunk_bound {p : epLaw (epfVec ι M)} (hh : 0 < h) (hm : h ≤ M)
    (hj : ℕ) (hp : ∀ z, p.E (fun x => epfKernel hj (x-z)) ≤ A)
    (z c : epfVec ι M) :
    ‖epfChunk p h hj z c‖ * h^Fintype.card ι ≤ A := by
  have he : (M:ℂ)^Fintype.card ι * epfChunk p h hj z c =
      ∑ y : epfVec ι M, (epfKernel h y:ℂ) *
        p.ce (fun x => (epfKernel hj (x-z-y):ℂ) * epfWave (x-z-y) c) := by
    rw [epf_chunk_conv,← epLaw.mul_ce]
    simp_rw [epf_kernel_product]
    rw [epLaw.ce_sum]
    simp_rw [epLaw.mul_ce]
  have hb : (M:ℝ)^Fintype.card ι * ‖epfChunk p h hj z c‖ ≤
      ((M:ℝ)/h)^Fintype.card ι * A := by
    rw [← epf_kernel_sum M ι hh hm,sum_mul,← Complex.norm_natCast,
      ← norm_pow,← norm_mul,he]
    apply le_trans (norm_sum_le _ _)
    apply sum_le_sum
    intro y _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (epf_kernel_nn _ _)]
    apply mul_le_mul_of_nonneg_left _ (epf_kernel_nn _ _)
    refine (p.ce_le _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (epf_kernel_nn _ _),
      epf_wave_norm,mul_one,← sub_add_eq_sub_sub]
    exact hp _
  have hM : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

end EPFVBound

section EPFVLocal
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

noncomputable def epfPackets (p : epLaw (epfVec ι M)) (h j : ℕ) :=
  univ.filter (epfChunkLive p h j)

lemma epf_kernel_live (p : epLaw (epfVec ι M)) (hh : 0 < h) (hm : h ≤ M)
    (hj : 0 < j) (hp : ∀ z, p.E (fun x => epfKernel j (x-z)) ≤ A)
    (z : epfVec ι M) :
    p.E (fun x => epfKernel h (x-z)) * h^Fintype.card ι ≤
      (epfPackets p h j).card * A := by
  have he : ∑ c ∈ epfPackets p h j, epfChunk p h j z c =
      (p.E fun x => epfKernel h (x-z) : ℝ) := by
    refine Eq.trans ?_ (epf_chunk_sum p h hj z)
    refine sum_subset (filter_subset _ _) ?_
    intro c _ hc
    exact epf_chunk_zero p h j z c fun hl => hc (mem_filter.mpr ⟨mem_univ _,hl⟩)
  have hn : 0 ≤ p.E (fun x => epfKernel h (x-z)) :=
    sum_nonneg fun x _ => mul_nonneg (p.nn x) (epf_kernel_nn _ _)
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,← he]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun c _ => epf_chunk_bound hh hm j hp z c

lemma epfBox.mix_packets {p q : epLaw (epfVec ι M)} (hq : epfBox q v A)
    (hv : 0 < v) (hj : 0 < j) (hm : v*j=M)
    (hh : 0 < h) (hu : 16*h*U ≤ M) (hhm : h ≤ M)
    (hc : ((epfPackets (p.mix q) h j).card:ℝ) ≤ C * j^Fintype.card ι) :
    epfBox (p.mix q) U ((256*j/(h:ℝ))^Fintype.card ι * C * p.mass * A) := by
  intro z
  have hk (y : epfVec ι M) :
      (p.mix q).E (fun x => epfKernel j (x-y)) ≤ p.mass * (64^Fintype.card ι * A) := by
    rw [epLaw.mix_E,← p.E_const]
    apply p.E_mono
    intro x _
    simpa only [show ∀ z : epfVec ι M, x+z-y=z-(y-x) from fun _ => by abel] using
      hq.kernel hv hj hm (y-x)
  have hl := epf_kernel_live (p.mix q) hh hhm hj hk z
  have h₁ : (p.mix q).E (fun x => if epfCube U (x-z) then 1 else 0) *
      (1/4:ℝ)^Fintype.card ι ≤ (p.mix q).E (fun x => epfKernel h (x-z)) := by
    rw [← epLaw.E_mul]
    apply epLaw.E_mono
    intro x _
    split
    next hx => rw [one_mul]; exact epf_kernel_lower hh hu hx
    next => rw [zero_mul]; exact epf_kernel_nn _ _
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg p.mass_nn
    (mul_nonneg (by positivity : 0 ≤ (64:ℝ)^Fintype.card ι) hq.nn))
  refine le_of_mul_le_mul_right ?_ (show 0 < (1/4:ℝ)^Fintype.card ι * h^Fintype.card ι
    by positivity)
  rw [← mul_assoc]
  refine ((mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (hl.trans h₂)).trans_eq ?_
  rw [show (256:ℝ) = 4*64 by norm_num,div_pow,mul_pow,mul_pow,div_pow (1:ℝ)]
  field_simp
  ring

end EPFVLocal

section EPFVCount
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

lemma epf_grid_product_card {α : Type} [Fintype α] (T : Finset (ι → α))
    (S : ι → Finset α) (h : ∀ t ∈ T, ∀ i, t i ∈ S i)
    (hs : ∀ i, ((S i).card:ℝ) ≤ C) :
    (T.card:ℝ) ≤ C^Fintype.card ι := by
  let f (z : T) : ∀ i, ↥(S i) := fun i => ⟨z.val i,h z z.property i⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  have hl := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_pi] at hl
  simp only [Fintype.card_coe] at hl
  refine (Nat.cast_le.mpr hl : (T.card:ℝ) ≤ _).trans ?_
  rw [Nat.cast_prod,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hs i)

noncomputable def epfRadial (S : Finset (ZMod M)) (U : ℝ) :=
  S.biUnion fun z => univ.filter fun x => epfLen (x-z) ≤ U

lemma epf_radial_card (S : Finset (ZMod M)) (hu : 1 ≤ U) :
    ((epfRadial S U).card:ℝ) ≤ S.card * (16*U) := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z _
  refine (Nat.cast_le.mpr ?_).trans (epf_card_len M hu)
  apply card_le_card_of_injOn (fun x => x-z)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact sub_left_inj.mp he

def epfVNet (p : epLaw (epfVec ι M)) (h j : ℕ) (A C : ℝ) : Prop :=
  ∀ i : ι, ∃ S : Finset (ZMod M), (S.card:ℝ) ≤ C ∧
    ∀ t, p.vhat t ≠ 0 → epfCube (2*h) t → ∃ z ∈ S, epfLen (t i-z) ≤ A*j

lemma epfVNet.count {p : epLaw (epfVec ι M)}
    (hp : epfVNet p h j A C) (ha : 1 ≤ A) (hj : 0 < j) :
    ((epfPackets p h j).card:ℝ) ≤ (C * (16*(A+2)))^Fintype.card ι * j^Fintype.card ι := by
  choose S hs he using hp
  rw [← mul_pow]
  apply epf_grid_product_card _ (fun i => epfRadial (S i) ((A+2)*j))
  · intro c hc i
    obtain ⟨t,ht,ht',ht''⟩ := (mem_filter.mp hc).2
    obtain ⟨z,hz,hz'⟩ := he i t ht ht'
    refine mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    refine (epf_len_tri _ (t i) _).trans ?_
    rw [epf_len_sub_comm (c i)]
    have hi : epfLen (t i-c i) ≤ 2*j := ht'' i
    linarith
  intro i
  have hU : 1 ≤ (A+2)*(j:ℝ) := one_le_mul_of_one_le_of_one_le (by linarith)
    (by exact_mod_cast hj)
  refine (epf_radial_card _ hU).trans ?_
  rw [mul_assoc C, mul_assoc (16:ℝ)]
  exact mul_le_mul_of_nonneg_right (hs i) (by linarith)

end EPFVCount

section EPFVRate
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

lemma epfBox.enlarge {p : epLaw (epfVec ι M)} (hp : epfBox p u A)
    (hu : 0 < u) (hm : u ≤ M) (hc : 0 ≤ C) :
    epfBox p (C*u) ((16*(1+C)^2)^Fintype.card ι * A) := by
  intro z
  have he : p.E (fun x => if epfCube (C*u) (x-z) then 1 else 0) ≤
      p.E (fun x => (1+C)^(2*Fintype.card ι) *
        ∏ i, 1/epfWt (1/u) ((x-z) i)^2) := by
    apply p.E_mono
    intro x _
    rw [pow_mul,← card_univ,← prod_const,← prod_mul_distrib]
    split
    next hx =>
      apply one_le_prod₀
      intro i _
      have h := epf_wt_bound (a:=1/(u:ℝ)) (by positivity) (hx i)
      rw [one_div,inv_mul_eq_div,mul_div_cancel_right₀ _ (by positivity)] at h
      rw [← mul_div_assoc,mul_one,one_le_div (pow_pos (epf_wt_pos (by positivity) _) _)]
      rw [one_div]
      exact pow_le_pow_left₀ (epf_wt_pos (by positivity) _).le h _
    next =>
      apply prod_nonneg
      intro i _
      exact mul_nonneg (sq_nonneg _) (by positivity)
  rw [epLaw.mul_E] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (hp.decay hu hm _) (by positivity)).trans_eq ?_)
  rw [pow_mul,mul_pow]
  ring

lemma epfVNet.mix {m : ℕ} {p q : epLaw (epfVec ι (2^m))} {L : ℝ}
    (hp : epfVNet (p.mix q) (2^(m-u-10)) (2^(m-v)) A C) (ha : 1 ≤ A)
    (hq : epfBox q (2^v) L) (hu : u ≤ v) (hm : v+10 ≤ m) :
    epfBox (p.mix q) (2^u) ((4194304*C*(A+2)/(2:ℝ)^(v-u))^Fintype.card ι *
      p.mass * L) := by
  let h := 2^(m-u-10)
  let j := 2^(m-v)
  have he : 2^v*j=2^m := by
    unfold j
    rw [← pow_add]
    congr 1
    omega
  have hf : 2^u*h*2^10=2^m := by
    unfold h
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hj : 0 < j := by unfold j; positivity
  have hh : 0 < h := by unfold h; positivity
  have h₁ : 16*(h:ℝ)*2^u ≤ (↑(2^m:ℕ):ℝ) := by
    rw [← hf]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (by positivity : 0 ≤ (2:ℝ)^u)]
  have h₂ : h ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [← show ((↑(2^v:ℕ)):ℝ) = 2^v by norm_cast] at hq
  apply (hq.mix_packets (by positivity) hj he hh h₁ h₂ (hp.count ha hj)).mono
  have he' : (j:ℝ) * 2^(v-u) = (h:ℝ) * 2^10 := by
    unfold h j
    push_cast
    rw [← pow_add,← pow_add]
    congr 1
    omega
  rw [← mul_pow]
  apply le_of_eq
  congr 3
  field_simp
  rw [show (4194304:ℝ)=256*16*2^10 by norm_num]
  linear_combination 4096*C*he'

end EPFVRate

section EPFWeight
open Finset AddChar ZMod
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M h j u v : ℕ} [NeZero M] {A C U : ℝ}

noncomputable def epfVecWt (U : ℝ) (x : epfVec ι M) : ℝ :=
  ∏ i, epfWt (1/U) (x i)

lemma epf_vecwt_one (h : 0 < U) (x : epfVec ι M) : 1 ≤ epfVecWt U x :=
  one_le_prod₀ fun _ _ => epf_wt_one (by positivity) _

lemma epf_vecwt_pos (h : 0 < U) (x : epfVec ι M) : 0 < epfVecWt U x :=
  one_pos.trans_le (epf_vecwt_one h _)

lemma epf_vecwt_neg (U : ℝ) (x : epfVec ι M) : epfVecWt U (-x) = epfVecWt U x := by
  simp only [epfVecWt,Pi.neg_apply,epf_wt_neg]

lemma epf_vecwt_add (h : 0 < U) (x y : epfVec ι M) :
    epfVecWt U (x+y) ≤ epfVecWt U x * epfVecWt U y := by
  unfold epfVecWt
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => (epf_wt_pos (by positivity) _).le)
    (fun _ _ => epf_wt_add (by positivity) _ _)

lemma epf_vecwt_mono {V : ℝ} (hu : 0 < U) (h : U ≤ V) (x : epfVec ι M) :
    epfVecWt V x ≤ epfVecWt U x := by
  have hv := hu.trans_le h
  exact prod_le_prod₀ (fun _ _ => (epf_wt_pos (by positivity) _).le)
    (fun _ _ => epf_wt_mono (one_div_le_one_div_of_le hu h) _)

lemma epf_vecwt_sum {α : Type} (h : 0 < U) (s : Finset α) (f : α → epfVec ι M) :
    epfVecWt U (∑ i ∈ s, f i) ≤ ∏ i ∈ s, epfVecWt U (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [epfVecWt,epf_wt_zero]
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (epf_vecwt_add h _ _).trans (mul_le_mul_of_nonneg_left ih
      (epf_vecwt_pos h _).le)

lemma epf_wt_sum {α : Type} {a : ℝ} (h : 0 ≤ a) (s : Finset α) (f : α → ZMod M) :
    epfWt a (∑ i ∈ s, f i) ≤ ∏ i ∈ s, epfWt a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [epf_wt_zero]
  | @insert x s ha ih =>
    rw [sum_insert ha,prod_insert ha]
    exact (epf_wt_add h _ _).trans (mul_le_mul_of_nonneg_left ih
      (epf_wt_pos h _).le)

lemma epfCube.weight (hu : 0 < U) {x : epfVec ι M} (h : epfCube (A*U) x) :
    epfVecWt U x ≤ (1+A)^Fintype.card ι := by
  rw [← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => (epf_wt_pos (by positivity) _).le) ?_
  intro i _
  refine (epf_wt_bound (by positivity) (h i)).trans_eq ?_
  field_simp

lemma epf_vecwt_pi {α : Type} [Fintype α] (U : ℝ) (x : α → epfVec ι M) :
    epfVecWt U (fun e : α × ι => x e.1 e.2) = ∏ a, epfVecWt U (x a) := by
  simp only [epfVecWt,Fintype.prod_prod_type]

end EPFWeight
section EPFSigned
open Finset AddChar ZMod
open scoped Classical

variable {α β γ G : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype G]
    [AddCommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]

structure epfSigned (α : Type) [Fintype α] where
  w : α → ℂ
  p : epLaw α

noncomputable def epfSigned.val (f : epfSigned α) (F : α → ℂ) : ℂ :=
  ∑ x, f.w x * F x

noncomputable def epfSigned.positive (p : epLaw α) : epfSigned α :=
  ⟨fun x => p.w x,p⟩

noncomputable def epfSigned.push (f : epfSigned α) (g : α → β) : epfSigned β :=
  ⟨fun y => ∑ x, if g x = y then f.w x else 0,f.p.push g⟩

noncomputable def epfSigned.mix (f g : epfSigned G) : epfSigned G :=
  ⟨fun z => ∑ x, f.w x * g.w (z-x),f.p.mix g.p⟩

noncomputable def epfSigned.tuple (f : ∀ i, epfSigned (X i)) : epfSigned (∀ i, X i) :=
  ⟨fun x => ∏ i, (f i).w (x i),epLaw.tuple fun i => (f i).p⟩

noncomputable def epfSigned.prod (f : epfSigned α) (g : epfSigned β) : epfSigned (α × β) :=
  ⟨fun x => f.w x.1 * g.w x.2, f.p.prod g.p⟩

def epfBound (f : epfSigned α) (W : α → ℝ) : Prop :=
  ∀ x, ‖f.w x‖ * W x ≤ f.p.w x

lemma epfSigned.mix_val (f g : epfSigned G) (F : G → ℂ) :
    (f.mix g).val F = f.val fun x => g.val fun y => F (x+y) := by
  simp only [val,mix,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  symm
  apply Fintype.sum_equiv (Equiv.addLeft x)
  intro y
  simp

lemma epfSigned.push_val (f : epfSigned α) (g : α → β) (F : β → ℂ) :
    (f.push g).val F = f.val fun x => F (g x) := by
  simp only [val,push,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

lemma epfSigned.prod_val (f : epfSigned α) (g : epfSigned β) (F : α × β → ℂ) :
    (f.prod g).val F = f.val fun x => g.val fun y => F (x,y) := by
  simp only [val,prod,Fintype.sum_prod_type,mul_sum,mul_assoc]

lemma epfSigned.tuple_val (f : ∀ i, epfSigned (X i)) (F : ∀ i, X i → ℂ) :
    (epfSigned.tuple f).val (fun x => ∏ i, F i (x i)) = ∏ i, (f i).val (F i) := by
  simp only [val,tuple,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => (f i).w a * F i a)).symm

lemma epfSigned.val_congr (f : epfSigned α) {F G : α → ℂ}
    (h : ∀ x, f.w x ≠ 0 → F x = G x) : f.val F = f.val G := by
  apply sum_congr rfl
  intro x _
  rcases eq_or_ne (f.w x) 0 with he|hx
  · rw [he,zero_mul,zero_mul]
  · rw [h _ hx]

lemma epfSigned.val_mul (f : epfSigned α) (F : α → ℂ) (z : ℂ) :
    f.val (fun x => F x*z) = f.val F*z := by simp only [val,sum_mul,mul_assoc]

lemma epfSigned.mul_val (f : epfSigned α) (z : ℂ) (F : α → ℂ) :
    f.val (fun x => z*F x) = z*f.val F := by
  simp only [val,mul_sum]
  exact sum_congr rfl fun x _ => mul_left_comm _ _ _

lemma epfSigned.val_comm (f : epfSigned α) (g : epfSigned β) (F : α → β → ℂ) :
    f.val (fun x => g.val (F x)) = g.val (fun y => f.val fun x => F x y) := by
  simp only [val,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end EPFSigned

section EPFBound
open Finset AddChar ZMod
open scoped Classical

variable {α β γ G : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype G]
    [AddCommGroup G] {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]

variable {f : epfSigned α} {U V : α → ℝ} {M : ℕ} [NeZero M] {A : ℝ} {r : ℕ}

lemma epfBound.pos (hf : epfBound f U) (hu : ∀ x, 0 < U x)
    {x : α} (hx : f.w x ≠ 0) : 0 < f.p.w x :=
  (mul_pos (norm_pos_iff.mpr hx) (hu x)).trans_le (hf x)

lemma epfBound.mono (hf : epfBound f U) (hv : ∀ x, V x ≤ U x) :
    epfBound f V := fun x => (mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)).trans (hf x)

lemma epfBound.push (hf : epfBound f U) (g : α → β) (W : β → ℝ)
    (hw : ∀ y, 0 ≤ W y) (hh : ∀ x, f.w x ≠ 0 → W (g x) ≤ U x) :
    epfBound (f.push g) W := by
  intro y
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw y)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  change ‖if g x = y then f.w x else 0‖ * W y ≤ (f.p.slice g y).w x
  rw [epLaw.slice_w]
  split
  next he =>
    rcases eq_or_ne (f.w x) 0 with hz|hz
    · simpa only [hz,norm_zero,zero_mul] using f.p.nn x
    rw [← he]
    exact (mul_le_mul_of_nonneg_left (hh _ hz) (norm_nonneg _)).trans (hf _)
  next => rw [norm_zero,zero_mul]

lemma epfBound.mix {f g : epfSigned G} {W : G → ℝ}
    (hf : epfBound f W) (hg : epfBound g W) (hw : ∀ x, 0 ≤ W x)
    (hh : ∀ x y, W (x+y) ≤ W x * W y) : epfBound (f.mix g) W := by
  intro z
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (hw z)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [norm_mul]
  have he := hh x (z-x)
  rw [add_sub_cancel] at he
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (mul_nonneg (norm_nonneg _) (hw _)) (f.p.nn _)

lemma epfBound.prod {g : epfSigned β} {W : β → ℝ} (hf : epfBound f U)
    (hg : epfBound g W) (hw : ∀ x, 0 ≤ W x) :
    epfBound (f.prod g) (fun x => U x.1*W x.2) := by
  rintro ⟨x,y⟩
  simp only [epfSigned.prod,epLaw.prod,norm_mul]
  rw [mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (mul_nonneg (norm_nonneg _) (hw _)) (f.p.nn _)

lemma epfBound.tuple (g : ∀ i, epfSigned (X i)) (W : ∀ i, X i → ℝ)
    (hg : ∀ i, epfBound (g i) (W i)) (hw : ∀ i x, 0 ≤ W i x) :
    epfBound (epfSigned.tuple g) (fun x => ∏ i, W i (x i)) := by
  intro x
  simp only [epfSigned.tuple,epLaw.tuple,norm_prod,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (norm_nonneg _) (hw i _)) (fun i _ => hg i _)

def epfLiftDom (g : epfSigned (epfVec ι M)) (r : ℕ) (A : ℝ) :=
  epfBound g (fun x => epfVecWt A x ^ r)

lemma epfLiftDom.mix {f g : epfSigned (epfVec ι M)} (ha : 0 < A)
    (hf : epfLiftDom f r A) (hg : epfLiftDom g r A) : epfLiftDom (f.mix g) r A := by
  apply epfBound.mix hf hg (fun x => pow_nonneg (epf_vecwt_pos ha _).le _)
  intro x y
  simpa only [mul_pow] using pow_le_pow_left₀ (epf_vecwt_pos ha _).le
    (epf_vecwt_add ha x y) r

end EPFBound

section EPFDeck
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n u v w m L M : ℕ} [NeZero L] [NeZero M]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : ℝ}

abbrev epfDown (hm : M ∣ L) : ZMod L →+* ZMod M := ZMod.castHom hm _

lemma epf_down_len (hm : M ∣ L) (x : ZMod L) :
    epfLen (epfDown hm x) ≤ epfLen x := by
  conv_lhs => rw [← ZMod.coe_valMinAbs x,map_intCast]
  rw [epf_len_eq x]
  exact epf_len_zcast _

lemma epf_down_dvd (hq : n ∣ L) {x : ZMod L} (hx : (n : ZMod L) ∣ x) :
    (n:ℤ) ∣ x.valMinAbs := by
  obtain ⟨y,hy⟩ := hx
  have hh : (x.valMinAbs:ZMod n) = 0 := by
    let d := ZMod.castHom hq (ZMod n)
    rw [← map_intCast d,ZMod.coe_valMinAbs,hy,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh

noncomputable def epfTotal (hm : M ∣ L) (x : epfVec ι L) : ZMod M :=
  ∑ i, epfDown hm (x i)

lemma epf_total_add (hm : M ∣ L) (x y : epfVec ι L) :
    epfTotal hm (x+y) = epfTotal hm x + epfTotal hm y := by
  simp only [epfTotal,Pi.add_apply,map_add,sum_add_distrib]

lemma epf_total_sub (hm : M ∣ L) (x y : epfVec ι L) :
    epfTotal hm (x-y) = epfTotal hm x - epfTotal hm y := by
  simp only [epfTotal,Pi.sub_apply,map_sub,sum_sub_distrib]

lemma epf_total_wt (hm : M ∣ L) (hu : 0 < U) (x : epfVec ι L) :
    epfWt (1/U) (epfTotal hm x) ≤ epfVecWt U x := by
  refine (epf_wt_sum (by positivity) _ _).trans ?_
  refine prod_le_prod₀ (fun _ _ => (epf_wt_pos (by positivity) _).le) ?_
  exact fun _ _ => epf_wt_bound (by positivity) (epf_down_len hm _)

def epfMesh (B : Finset ℕ) (u : ℕ) (x : epfVec B L) :=
  ∀ b : B, (epfQ b u:ZMod L) ∣ x b

lemma epf_power_dvd (b : ℕ) (h : u ≤ v) : epfQ b u ∣ epfQ b v :=
  ⟨_,epfQ_ratio b h⟩

lemma epfMesh.add {x y : epfVec B L} (hx : epfMesh B u x) (hy : epfMesh B u y) :
    epfMesh B u (x+y) := fun b => dvd_add (hx b) (hy b)

lemma epfMesh.neg {x : epfVec B L} (hx : epfMesh B u x) :
    epfMesh B u (-x) := fun b => dvd_neg.mpr (hx b)

lemma epfMesh.mono {x : epfVec B L} (hx : epfMesh B v x) (h : u ≤ v) :
    epfMesh B u x := fun b => (map_dvd (Nat.castRingHom (ZMod L))
      (epf_power_dvd b h)).trans (hx b)

lemma epfMesh.sum {α : Type} {s : Finset α} {f : α → epfVec B L}
    (hf : ∀ i ∈ s, epfMesh B u (f i)) : epfMesh B u (∑ i ∈ s, f i) := by
  intro b
  rw [Finset.sum_apply]
  exact dvd_sum fun i hi => hf i hi b

lemma epf_mesh_exists (hb : epfModel B p) (M u : ℕ) (hm : 0 < M) :
    ∃ L : ℕ, 0 < L ∧ M ∣ L ∧ ∀ b : B, epfQ b u ∣ L := by
  refine ⟨M*∏ b : B, epfQ b u,mul_pos hm (prod_pos fun b _ =>
    epfQ_pos (hb.radix _ b.2) u),dvd_mul_right _ _,?_⟩
  intro b
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ (mem_univ b)) _

end EPFDeck

section EPFUnwrap
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n u v w m L M : ℕ} [NeZero L] [NeZero M]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : ℝ}

lemma epf_len_cast_exact (hn : n ≤ M/2) : epfLen (n:ZMod M) = n := by
  rw [epfLen,ZMod.valMinAbs_natCast_of_le_half hn,Int.natAbs_natCast]

lemma epf_len_abs (z : ℤ) (hz : z.natAbs ≤ M/2) :
    epfLen (z:ZMod M) = z.natAbs := by
  rcases z.natAbs_eq with h|h
  · conv_lhs => rw [h,Int.cast_natCast]
    exact epf_len_cast_exact hz
  conv_lhs => rw [h,Int.cast_neg,Int.cast_natCast,epf_len_neg]
  exact epf_len_cast_exact hz

lemma epf_cube_nat {x : epfVec ι M} (h : epfCube n x) (i : ι) :
    (x i).valMinAbs.natAbs ≤ n := Nat.cast_le.mp (h i)

lemma epf_total_small (hm : M ∣ L) {x : epfVec ι L} (h : epfCube n x)
    (hu : 2*Fintype.card ι*n ≤ M) :
    epfLen (epfTotal hm x) = (↑((∑ i, (x i).valMinAbs).natAbs):ℝ) := by
  have he : epfTotal hm x = ((∑ i, (x i).valMinAbs:ℤ):ZMod M) := by
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [← ZMod.coe_valMinAbs (x i),map_intCast]
  rw [he]
  apply epf_len_abs
  apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr
  have hl : (∑ i, (x i).valMinAbs).natAbs ≤ ∑ _ : ι, n := by
    have H := Int.natAbs_sum_le (f:=fun i => (x i).valMinAbs) univ
    exact H.trans (sum_le_sum fun i _ => epf_cube_nat h i)
  rw [sum_const,card_univ,smul_eq_mul] at hl
  exact (Nat.mul_le_mul_right _ hl).trans (by simpa only [mul_assoc,mul_comm,mul_left_comm]
    using hu)

lemma epf_mesh_decode {l c : ℕ} (hb : epfModel B p)
    (hL : ∀ b : B, epfQ b l ∣ L) (hl : l ≤ u)
    {x : epfVec B L} (hx : epfMesh B l x) (hc : epfCube (↑(c*2^u:ℕ)) x) :
    ∃ z : B → ℤ, ∀ b, (x b).valMinAbs = (epfQ b l : ℤ)*z b ∧ (z b).natAbs ≤ c*2^(u-l) := by
  choose z hz using fun b : B => epf_down_dvd (hL b) (hx b)
  refine ⟨z,fun b => ⟨hz b,?_⟩⟩
  have he := epf_cube_nat hc b
  rw [hz,Int.natAbs_mul,Int.natAbs_natCast] at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^l by positivity)
  refine ((Nat.mul_le_mul_right _ (epfQ_ge (hb.radix _ b.2) _)).trans he).trans_eq ?_
  rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hl]

end EPFUnwrap

section EPFNearCard
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n u v w m L M : ℕ} [NeZero L] [NeZero M]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : ℝ}

variable {l c : ℕ} {T : ℕ → ℝ}

def epfNearLift (hm : M ∣ L) (B : Finset ℕ) (a l c : ℕ) (x : epfVec B L) :=
  epfMesh B l x ∧ epfLen (epfTotal hm x) ≤ c*2^a

lemma epfNearLift.diff {hm : M ∣ L} {x y : epfVec B L}
    (hx : epfNearLift hm B a l c x) (hy : epfNearLift hm B a l c y) :
    epfNearLift hm B a l (2*c) (x-y) := by
  constructor
  · rw [sub_eq_add_neg]
    exact hx.1.add hy.1.neg
  rw [epf_total_sub,Nat.cast_mul,Nat.cast_ofNat]
  exact (epf_len_sub _ _).trans ((add_le_add hx.2 hy.2).trans_eq (by ring))

lemma epf_near_lift_card (hm : M ∣ L) (hb : epfModel B p)
    (hL : ∀ b : B, epfQ b l ∣ L) (hl : l ≤ u)
    (hu : 2*Fintype.card B*(c*2^u) ≤ M) (hc : 0 < c)
    (hT : epfRelation B T a l u) (S : Finset (epfVec B L))
    (hS : ∀ x ∈ S, epfNearLift hm B a l c x ∧ epfCube (↑(c*2^u:ℕ)) x) :
    (S.card:ℝ) * 2^(l-a) ≤ T c * 2^(2*(u-l)) := by
  choose z hz using fun x : S =>
    epf_mesh_decode hb hL hl (hS x x.2).1.1 (hS x x.2).2
  have hi : Function.Injective z := by
    intro x y he
    apply Subtype.ext
    funext b
    rw [← ZMod.coe_valMinAbs (x.val b),← ZMod.coe_valMinAbs (y.val b),
      (hz x b).1,(hz y b).1,he]
  have hr := hT c hc (univ.image z)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hr
  apply hr
  intro t ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp ht
  refine ⟨fun b => (hz x b).2,?_⟩
  have he := (hS _ x.2).1.2
  rw [epf_total_small hm (hS _ x.2).2 hu] at he
  simp_rw [← show ∀ b, (x.val b).valMinAbs = (epfQ b l:ℤ)*z x b from fun b => (hz x b).1]
  exact_mod_cast he

end EPFNearCard

section EPFNearBox
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n u v w m L M : ℕ} [NeZero L] [NeZero M]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : ℝ}

variable {l c : ℕ} {T : ℕ → ℝ}

noncomputable def epfNearLaw (hm : M ∣ L) (B : Finset ℕ) (a l c : ℕ) :
    epLaw (epfVec B L) :=
  ⟨fun x => if epfNearLift hm B a l c x then 1 else 0,
    fun _ => by split <;> norm_num⟩

noncomputable def epfLiftCount (T : ℕ → ℝ) (a l u c : ℕ) :=
  max 1 (T (2*c)) * 2^(2*(u-l)) / 2^(l-a)

lemma epf_lift_count_nn (T : ℕ → ℝ) (a l u c : ℕ) : 0 ≤ epfLiftCount T a l u c :=
  div_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity))
    (by positivity)

lemma epf_near_box (hm : M ∣ L) (hb : epfModel B p)
    (hL : ∀ b : B, epfQ b l ∣ L) (hl : l ≤ u)
    (hu : 2*Fintype.card B*(2*c*2^u) ≤ M) (hc : 0 < c)
    (hT : epfRelation B T a l u) :
    epfBox (epfNearLaw hm B a l c) (2^u) (epfLiftCount T a l u c) := by
  intro z
  let S := univ.filter fun x : epfVec B L =>
    epfNearLift hm B a l c x ∧ epfCube (2^u) (x-z)
  have he : (epfNearLaw hm B a l c).E
      (fun x => if epfCube (2^u) (x-z) then 1 else 0) = S.card := by
    rw [← sum_boole]
    apply sum_congr rfl
    intro x _
    simp only [epfNearLaw]
    split_ifs <;> simp_all only [and_true,true_and,false_and,and_false,mul_one,mul_zero,
      zero_mul,ite_true,ite_false] <;> tauto
  refine he.le.trans ?_
  rcases S.eq_empty_or_nonempty with h|⟨t,ht⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact epf_lift_count_nn _ _ _ _ _
  have hx := (mem_filter.mp ht).2
  have H := epf_near_lift_card hm hb hL hl hu (by positivity) hT (S.image (fun x => x-t))
  rw [card_image_of_injective _ (fun x y h => sub_left_inj.mp h)] at H
  refine (le_div_iff₀ (by positivity)).mpr
    ((H ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  intro d hd
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hd
  have hy := (mem_filter.mp hx').2
  refine ⟨hy.1.diff hx.1,?_⟩
  rw [show x-t=(x-z)+ -(t-z) by abel]
  refine (hy.2.add hx.2.neg).mono ?_
  push_cast
  have : (1:ℝ) ≤ c := by exact_mod_cast hc
  nlinarith [show (0:ℝ) ≤ 2^u by positivity]

end EPFNearBox

section EPFNearSum
open Finset AddChar ZMod
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b k n u v w m L M : ℕ} [NeZero L] [NeZero M]
    {ι : Type} [Fintype ι] [DecidableEq ι] {U : ℝ}

variable {l c : ℕ} {T : ℕ → ℝ}

lemma epf_near_sum (hm : M ∣ L) (hb : epfModel B p)
    (hL : ∀ b : B, epfQ b l ∣ L) (hl : l ≤ u)
    (hu : 2*Fintype.card B*(2*c*2^u) ≤ M) (hc : 0 < c)
    (hm' : 2^u ≤ M) (hT : epfRelation B T a l u) :
    ∑ x : epfVec B L, (if epfNearLift hm B a l c x then
        1 / epfVecWt (2^u) x ^2 else 0) ≤
      16^Fintype.card B * epfLiftCount T a l u c := by
  have he := epf_near_box hm hb hL hl hu hc hT
  rw [← show (↑(2^u:ℕ):ℝ) = 2^u by norm_cast] at he
  have hz : 2^u ≤ L := hm'.trans (Nat.le_of_dvd (NeZero.pos L) hm)
  refine le_trans ?_ (he.decay (by positivity) hz 0)
  apply sum_le_sum
  intro x _
  simp only [epfNearLaw,epfVecWt,sub_zero,Nat.cast_pow,Nat.cast_ofNat,prod_div_distrib,
    prod_const_one,prod_pow,ite_mul,zero_mul,one_mul]
  exact le_rfl

def epfRowVec {α β G : Type} (x : α × β → G) (i : α) (j : β) := x (i,j)

def epfNearTuple (hm : M ∣ L) (B : Finset ℕ) (a l c : ℕ) (x : epfVec (ι × B) L) :=
  ∀ i, epfNearLift hm B a l c (epfRowVec x i)

lemma epf_near_tuple_sum (ι : Type) [Fintype ι] [DecidableEq ι] (hm : M ∣ L) (hb : epfModel B p)
    (hL : ∀ b : B, epfQ b l ∣ L) (hl : l ≤ u)
    (hu : 2*Fintype.card B*(2*c*2^u) ≤ M) (hc : 0 < c)
    (hm' : 2^u ≤ M) (hT : epfRelation B T a l u) :
    ∑ x : epfVec (ι × B) L, (if epfNearTuple hm B a l c x then
        1 / epfVecWt (2^u) x ^2 else 0) ≤
      (16^Fintype.card B * epfLiftCount T a l u c)^Fintype.card ι := by
  let W (x : epfVec B L) := if epfNearLift hm B a l c x then
        1 / epfVecWt (2^u) x ^2 else 0
  have hw (x : epfVec B L) : 0 ≤ W x := by unfold W; split <;> positivity
  have he : ∑ x : ι → epfVec B L, ∏ i, W (x i) ≤
      (16^Fintype.card B * epfLiftCount T a l u c)^Fintype.card ι := by
    rw [← Fintype.prod_sum (fun _ : ι => W),prod_const,card_univ]
    exact pow_le_pow_left₀ (sum_nonneg fun x _ => hw x)
      (epf_near_sum hm hb hL hl hu hc hm' hT) _
  refine Eq.trans_le ?_ he
  apply Fintype.sum_equiv (Equiv.curry ι B (ZMod L))
  intro x
  change _ = ∏ i, W (epfRowVec x i)
  split
  next h =>
    simp only [W,if_pos (h _),prod_div_distrib,prod_const_one,prod_pow]
    rw [← epf_vecwt_pi]
    rfl
  next h =>
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

end EPFNearSum
section EPFRows
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

abbrev epfR := Fin 12
abbrev epfDeck (B : Finset ℕ) (L : ℕ) := epfVec B L
abbrev epfTray (B : Finset ℕ) (L : ℕ) := epfVec (epfR × B) L
abbrev epfLiftRows (B : Finset ℕ) (L : ℕ) := epfR × epfR → epfDeck B L
abbrev epfColumns (B : Finset ℕ) (L : ℕ) := epfLiftRows B L × epfTray B L
abbrev epfLiftCoord (B : Finset ℕ) := (epfR × epfR) ⊕ epfR × B

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G]

def epfSign (i : epfR) (x : G) := if i.val < 6 then x else -x

lemma epf_sign_add (i : epfR) (x y : G) :
    epfSign i (x+y) = epfSign i x + epfSign i y := by
  unfold epfSign
  split <;> simp [add_comm]

noncomputable def epfTotals (x : epfColumns B L) : epfTray B L := fun e =>
  (∑ j, epfSign j (x.1 (e.1,j) e.2)) + x.2 e

noncomputable def epfProjection (hm : M ∣ L) (x : epfColumns B L) :
    epfVec (epfLiftCoord B) M :=
  Sum.elim (fun e => epfTotal hm (x.1 e)) (fun e => epfDown hm (epfTotals x e))

noncomputable def epfBatch (p : epLaw (epfDeck B L)) (q : epLaw (epfTray B L)) :
    epLaw (epfColumns B L) :=
  (epLaw.tuple fun _ : epfR × epfR => p).prod q

noncomputable def epfLiftLaw (hm : M ∣ L) (p : epLaw (epfDeck B L))
    (q : epLaw (epfTray B L)) := (epfBatch p q).push (epfProjection hm)

lemma epf_totals_add (x y : epfColumns B L) :
    epfTotals (x+y) = epfTotals x + epfTotals y := by
  funext e
  simp only [epfTotals,Prod.fst_add,Prod.snd_add,Pi.add_apply,epf_sign_add,sum_add_distrib]
  abel

lemma epf_projection_add (hm : M ∣ L) (x y : epfColumns B L) :
    epfProjection hm (x+y) = epfProjection hm x + epfProjection hm y := by
  funext e
  cases e <;> simp only [epfProjection,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,
    Prod.fst_add,epf_total_add,epf_totals_add,map_add]

lemma epLaw.prod_mix {H : Type} [Fintype H] [AddCommGroup H] [Fintype G]
    (p q : epLaw G) (r s : epLaw H) :
    (p.mix q).prod (r.mix s) = (p.prod r).mix (q.prod s) := by
  apply epLaw.ext
  funext x
  simp only [prod,mix,Fintype.sum_prod_type,Prod.fst_sub,Prod.snd_sub,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

lemma epf_batch_mix (p q : epLaw (epfDeck B L)) (r s : epLaw (epfTray B L)) :
    epfBatch (p.mix q) (r.mix s) = (epfBatch p r).mix (epfBatch q s) := by
  rw [epfBatch,epLaw.tuple_mix (fun _ : epfR × epfR => p) (fun _ => q),epLaw.prod_mix]
  rfl

lemma epf_lift_mix (hm : M ∣ L) (p q : epLaw (epfDeck B L)) (r s : epLaw (epfTray B L)) :
    epfLiftLaw hm (p.mix q) (r.mix s) = (epfLiftLaw hm p r).mix (epfLiftLaw hm q s) := by
  rw [epfLiftLaw,epf_batch_mix,epLaw.push_mix _ _ _ (epf_projection_add hm)]
  rfl

end EPFRows

section EPFRowsWt
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

def epfMeshRows (B : Finset ℕ) (u : ℕ) (x : epfTray B L) :=
  ∀ i, epfMesh B u (epfRowVec x i)

lemma epfMeshRows.add {x y : epfTray B L} (hx : epfMeshRows B u x) (hy : epfMeshRows B u y) :
    epfMeshRows B u (x+y) := fun i => (hx i).add (hy i)

lemma epfMeshRows.mono {x : epfTray B L} (hx : epfMeshRows B u x) (h : l ≤ u) :
    epfMeshRows B l x := fun i => (hx i).mono h

lemma epfMesh.sign {x : epfDeck B L} (h : epfMesh B u x) (j : epfR) :
    epfMesh B u (epfSign j x) := by
  unfold epfSign
  split
  · exact h
  · exact h.neg

lemma epf_vecwt_sign (j : epfR) (x : epfDeck B L) :
    epfVecWt U (epfSign j x) = epfVecWt U x := by
  unfold epfSign
  split
  · rfl
  · exact epf_vecwt_neg _ _

lemma epf_total_sign (hm : M ∣ L) (j : epfR) (x : epfDeck B L) :
    epfTotal hm (epfSign j x) = epfSign j (epfTotal hm x) := by
  unfold epfSign
  split
  · rfl
  · simp only [epfTotal,Pi.neg_apply,map_neg,sum_neg_distrib]

lemma epf_total_sum {α : Type} (hm : M ∣ L) (s : Finset α) (f : α → epfDeck B L) :
    epfTotal hm (∑ i ∈ s, f i) = ∑ i ∈ s, epfTotal hm (f i) := by
  simp only [epfTotal,Finset.sum_apply,map_sum]
  exact sum_comm

lemma epf_row_totals (x : epfColumns B L) (i : epfR) :
    epfRowVec (epfTotals x) i =
      (∑ j, epfSign j (x.1 (i,j))) + epfRowVec x.2 i := by
  funext b
  simp only [epfRowVec,epfTotals,epfSign,Pi.add_apply,Finset.sum_apply]
  congr 1

lemma epfMeshRows.totals {x : epfColumns B L}
    (h : ∀ i, epfMesh B u (x.1 i)) (hx : epfMeshRows B u x.2) :
    epfMeshRows B u (epfTotals x) := by
  intro i
  rw [epf_row_totals]
  exact (epfMesh.sum (fun j _ => (h (i,j)).sign j)).add (hx i)

lemma epf_total_weight (hu : 0 < U) (x : epfColumns B L) :
    epfVecWt U (epfTotals x) ≤ (∏ i, epfVecWt U (x.1 i)) * epfVecWt U x.2 := by
  have he (y : epfTray B L) : epfVecWt U y = ∏ i, epfVecWt U (epfRowVec y i) :=
    epf_vecwt_pi U (epfRowVec y)
  rw [he,he x.2,Fintype.prod_prod_type,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => (epf_vecwt_pos hu _).le)
  intro i _
  rw [epf_row_totals]
  refine (epf_vecwt_add hu _ _).trans (mul_le_mul_of_nonneg_right ?_
    (epf_vecwt_pos hu _).le)
  simpa only [epf_vecwt_sign] using
    epf_vecwt_sum hu univ (fun j => epfSign j (x.1 (i,j)))

end EPFRowsWt

section EPFRowsSign
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

noncomputable def epfSignC (i : epfR) (z : ℂ) := if i.val < 6 then z else conj z

lemma epf_signC_norm (i : epfR) (z : ℂ) : ‖epfSignC i z‖ = ‖z‖ := by
  unfold epfSignC
  split <;> simp

lemma epf_signC_prod (z : ℂ) : ∏ i : epfR, epfSignC i z = ((‖z‖^12:ℝ):ℂ) := by
  have he : z * conj z = ((‖z‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have h : ∏ i : epfR, epfSignC i z = (z * conj z)^6 := by
    norm_num [epfR,Fin.prod_univ_succ,epfSignC]
    ring
  rw [h,he]
  push_cast
  ring

lemma epf_signC_sum {α : Type} [Fintype α] (i : epfR) (w : α → ℂ) (f : α → ZMod M)
    (t : ZMod M) :
    epfSignC i (∑ x, w x * stdAddChar (f x*t)) =
      ∑ x, epfSignC i (w x) * stdAddChar (epfSign i (f x) * t) := by
  unfold epfSignC epfSign
  by_cases h : i.val < 6
  · simp [h]
  simp only [if_neg h,map_sum,map_mul,epf_char_conj,neg_mul]

noncomputable def epfWaveRow (hm : M ∣ L) (x : epfTray B L) (t : epfVec epfR M) : ℂ :=
  ∏ i, stdAddChar (epfTotal hm (epfRowVec x i) * t i)

lemma epf_wave_row (hm : M ∣ L) (x : epfColumns B L) (t : epfVec epfR M) :
    epfWaveRow hm (epfTotals x) t =
      (∏ i : epfR × epfR, stdAddChar (epfSign i.2 (epfTotal hm (x.1 i)) * t i.1)) *
        epfWaveRow hm x.2 t := by
  rw [epfWaveRow,epfWaveRow,Fintype.prod_prod_type,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [epf_row_totals,epf_total_add,add_mul,map_add_eq_mul,epf_total_sum,sum_mul]
  simp only [epf_total_sign,epf_char_sum]

end EPFRowsSign

section EPFRowsWave
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

noncomputable def epfPattern (hm : M ∣ L) (f : epfSigned (epfDeck B L)) (t : ZMod M) :=
  f.val fun x => stdAddChar (epfTotal hm x*t)

noncomputable def epfMaskPattern (hm : M ∣ L) (g : epfSigned (epfTray B L))
    (t : epfVec epfR M) :=
  g.val fun x => epfWaveRow hm x t

noncomputable def epfAlternating (f : epfR → epfSigned (epfDeck B L)) (i : epfR × epfR) :
    epfSigned (epfDeck B L) :=
  ⟨fun x => epfSignC i.2 ((f i.1).w x),(f i.1).p⟩

noncomputable def epfExpand (f : epfR → epfSigned (epfDeck B L))
    (g : epfSigned (epfTray B L)) :=
  (epfSigned.tuple (epfAlternating f)).prod g

lemma epf_pattern_mix (hm : M ∣ L) (f g : epfSigned (epfDeck B L)) (t : ZMod M) :
    epfPattern hm (f.mix g) t = epfPattern hm f t * epfPattern hm g t := by
  simp only [epfPattern,epfSigned.mix_val,epf_total_add,add_mul,map_add_eq_mul,
    epfSigned.mul_val,epfSigned.val_mul]

lemma epf_mask_pattern_mix (hm : M ∣ L) (f g : epfSigned (epfTray B L))
    (t : epfVec epfR M) :
    epfMaskPattern hm (f.mix g) t = epfMaskPattern hm f t * epfMaskPattern hm g t := by
  have he (x y : epfTray B L) : epfWaveRow hm (x+y) t =
      epfWaveRow hm x t * epfWaveRow hm y t := by
    have hh (i : epfR) : epfRowVec (x+y) i = epfRowVec x i + epfRowVec y i := rfl
    simp only [epfWaveRow,hh,epf_total_add,add_mul,map_add_eq_mul,prod_mul_distrib]
  simp only [epfMaskPattern,epfSigned.mix_val,he,epfSigned.mul_val,epfSigned.val_mul]

lemma epf_expand_wave (hm : M ∣ L) (f : epfR → epfSigned (epfDeck B L))
    (g : epfSigned (epfTray B L)) (t : epfVec epfR M) :
    (epfExpand f g).val (fun x => epfWaveRow hm (epfTotals x) t) =
       ((∏ i, ‖epfPattern hm (f i) (t i)‖^12:ℝ):ℂ) * epfMaskPattern hm g t := by
  unfold epfExpand epfMaskPattern
  rw [epfSigned.prod_val]
  simp_rw [epf_wave_row,epfSigned.mul_val,epfSigned.val_mul]
  congr 1
  rw [epfSigned.tuple_val (epfAlternating f) (fun i x =>
    stdAddChar (epfSign i.2 (epfTotal hm x) * t i.1))]
  rw [Fintype.prod_prod_type,Complex.ofReal_prod]
  apply prod_congr rfl
  intro i _
  rw [← epf_signC_prod]
  apply prod_congr rfl
  intro j _
  exact (epf_signC_sum j ((f i).w) (epfTotal hm) (t i)).symm

end EPFRowsWave

section EPFRowsBound
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

lemma epf_expand_bound (hu : 0 < U)
    {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    (hf : ∀ i, epfLiftDom (f i) 2 U) (hg : epfLiftDom g 2 U) :
    epfBound (epfExpand f g) (fun x => epfVecWt U (epfTotals x)^2) := by
  let W (_ : epfR × epfR) (x : epfDeck B L) := epfVecWt U x^2
  have hh (i : epfR × epfR) : epfBound (epfAlternating f i) (W i) := by
    intro x
    simp only [W,epfAlternating,epf_signC_norm]
    exact hf _ _
  have he := epfBound.tuple (epfAlternating f) W hh (fun _ _ => sq_nonneg _)
  apply (he.prod hg (fun _ => sq_nonneg _)).mono
  intro x
  simpa only [W,mul_pow,prod_pow] using pow_le_pow_left₀ (epf_vecwt_pos hu _).le
    (epf_total_weight hu x) 2

lemma epf_expand_p {p : epLaw (epfDeck B L)}
    {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    (hf : ∀ i, (f i).p = p) :
    (epfExpand f g).p = epfBatch p g.p := by
  simp only [epfExpand,epfSigned.prod,epfSigned.tuple,epfAlternating,hf,epfBatch]

lemma epf_expand_nz {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {x : epfColumns B L} (h : (epfExpand f g).w x ≠ 0) :
    (∀ i : epfR × epfR, (f i.1).w (x.1 i) ≠ 0) ∧ g.w x.2 ≠ 0 := by
  rw [epfExpand,epfSigned.prod] at h
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp h
  refine ⟨fun i => ?_,hr⟩
  change ∏ i, (epfAlternating f i).w (x.1 i) ≠ 0 at hl
  have he := prod_ne_zero_iff.mp hl i (mem_univ i)
  change epfSignC i.2 ((f i.1).w (x.1 i)) ≠ 0 at he
  rwa [← norm_ne_zero_iff,epf_signC_norm,norm_ne_zero_iff] at he

def epfSliceData (hm : M ∣ L) (F : epfR → epfSigned (epfDeck B L))
    (p : epLaw (epfDeck B L)) (l u : ℕ) (z : epfVec epfR M) : Prop :=
  ∀ i, (F i).p = p ∧ epfLiftDom (F i) 2 (2^u) ∧
    ∀ x, (F i).w x ≠ 0 → epfMesh B l x ∧ epfLen (epfTotal hm x - z i) ≤ (2:ℝ)^l

def epfMaskData (g : epfSigned (epfTray B L)) (l u : ℕ) : Prop :=
  epfLiftDom g 2 (2^u) ∧ ∀ x, g.w x ≠ 0 → epfMeshRows B l x

lemma epf_expand_mesh {hm : M ∣ L} {p : epLaw (epfDeck B L)} {z : epfVec epfR M}
    {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    (hf : epfSliceData hm f p l u z) (hg : epfMaskData g l u)
    {x : epfColumns B L} (h : (epfExpand f g).w x ≠ 0) :
    epfMeshRows B l (epfTotals x) ∧ ∀ i : epfR × epfR,
       epfLen (epfTotal hm (x.1 i) - z i.1) ≤ (2:ℝ)^l := by
  obtain ⟨hh,h'⟩ := epf_expand_nz h
  exact ⟨epfMeshRows.totals (fun i => ((hf i.1).2.2 _ (hh i)).1) (hg.2 _ h'),
    fun i => ((hf i.1).2.2 _ (hh i)).2⟩

end EPFRowsBound

section EPFRowsMass
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

variable {hm : M ∣ L} {p : epLaw (epfDeck B L)} {z : epfVec epfR M}
    {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)} {A : ℝ}

lemma epf_expand_mass (hf : epfSliceData hm f p l u z) (hg : epfMaskData g l u)
    (hp : epfBox (epfLiftLaw hm p g.p) (2^l) A) (y : epfTray B L) :
    (∑ x ∈ univ.filter (fun x => epfTotals x = y), ‖(epfExpand f g).w x‖) *
      epfVecWt (2^u) y ^2 ≤ A := by
  let t : epfVec (epfLiftCoord B) M :=
    Sum.elim (fun i => z i.1) (fun i => epfDown hm (y i))
  have he := hp t
  rw [epfLiftLaw,epLaw.push_E,← epf_expand_p (g:=g) (f:=f) (fun i => (hf i).1)] at he
  refine le_trans ?_ he
  rw [sum_mul,sum_filter]
  apply sum_le_sum
  intro x _
  have hn : 0 ≤ (epfExpand f g).p.w x *
      (if epfCube (2^l) (epfProjection hm x-t) then 1 else 0) :=
    mul_nonneg ((epfExpand f g).p.nn _) (by split <;> norm_num)
  split
  next hx =>
    rcases eq_or_ne ((epfExpand f g).w x) 0 with hz|hz
    · rw [hz,norm_zero,zero_mul]
      exact hn
    obtain ⟨hl,hh⟩ := epf_expand_mesh hf hg hz
    have hc : epfCube (2^l) (epfProjection hm x-t) := by
      rintro (i|i)
      · exact hh i
      · simp only [epfProjection,t,Pi.sub_apply,hx,Sum.elim_inr,sub_self,epf_len_zero]
        positivity
    dsimp only
    rw [if_pos hc,mul_one,← hx]
    exact epf_expand_bound (f:=f) (g:=g) (by positivity) (fun i => (hf i).2.1) hg.1 x
  next => exact hn

lemma epf_expand_count {c : ℕ} (hf : epfSliceData hm f p l u z) (hg : epfMaskData g l u)
    (hp : epfBox (epfLiftLaw hm p g.p) (2^l) A)
    (H : epfTray B L → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hh : ∀ y, ‖H y‖ ≤ C)
    (hc : ∀ y, H y ≠ 0 → ∀ i, epfLen (epfTotal hm (epfRowVec y i)) ≤ c*2^a)
    (y : epfTray B L) :
    (∑ x ∈ univ.filter (fun x => epfTotals x = y), ‖(epfExpand f g).w x * H y‖)
      ≤ (if epfNearTuple hm B a l c y then 1 / epfVecWt (2^u) y ^2 else 0) * (A*C) := by
  split
  next =>
    simp_rw [norm_mul,← sum_mul]
    rw [← mul_assoc,one_div,inv_mul_eq_div]
    refine mul_le_mul ?_ (hh _) (norm_nonneg _) (div_nonneg hp.nn (sq_nonneg _))
    rw [le_div_iff₀ (pow_pos (epf_vecwt_pos (by positivity) _) _)]
    exact epf_expand_mass hf hg hp _
  next h =>
    rw [zero_mul]
    apply le_of_eq
    apply sum_eq_zero
    intro x hx
    by_contra hn
    obtain ⟨he,hH⟩ := mul_ne_zero_iff.mp (norm_ne_zero_iff.mp hn)
    refine h fun i => ⟨?_,hc _ hH i⟩
    rw [← (mem_filter.mp hx).2]
    exact (epf_expand_mesh hf hg he).1 i

end EPFRowsMass

section EPFRowsCount
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

variable {hm : M ∣ L} {p : epLaw (epfDeck B L)} {z : epfVec epfR M}
    {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)} {A : ℝ}

lemma epf_expand_ceiling {c : ℕ} (hf : epfSliceData hm f p l u z) (hg : epfMaskData g l u)
    (hp : epfBox (epfLiftLaw hm p g.p) (2^l) A)
    (H : epfTray B L → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hh : ∀ y, ‖H y‖ ≤ C)
    (hc : ∀ y, H y ≠ 0 → ∀ i, epfLen (epfTotal hm (epfRowVec y i)) ≤ c*2^a)
    {d : ℕ → ℕ → ℝ} (hb : epfModel B d)
    (hL : ∀ b : B, epfQ b l ∣ L) (hl : l ≤ u)
    (hu : 2*Fintype.card B*(2*c*2^u) ≤ M) (hc' : 0 < c)
    (hm' : 2^u ≤ M) {T : ℕ → ℝ} (hT : epfRelation B T a l u) :
    ‖(epfExpand f g).val (fun x => H (epfTotals x))‖ ≤
      (16^Fintype.card B * epfLiftCount T a l u c)^12 * (A*C) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise (g:=epfTotals)]
  have he := epf_near_tuple_sum epfR hm hb hL hl hu hc' hm' hT
  rw [show Fintype.card epfR = 12 by simp [epfR]] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (mul_nonneg hp.nn hC))
  rw [sum_mul]
  apply sum_le_sum
  intro y _
  refine Eq.trans_le ?_ (epf_expand_count hf hg hp H C hC hh hc y)
  apply sum_congr rfl
  intro x hx
  dsimp only
  rw [(mem_filter.mp hx).2]

end EPFRowsCount

section EPFRowsKernel
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

noncomputable def epfDualMass (hm : M ∣ L) (a : ℕ) (x : epfTray B L) :=
  ∑ t : epfVec epfR M, (epfKernel (2^(a-5)) t:ℂ) * epfWaveRow hm x t

lemma epf_dual_support (hm : M ∣ L) (a : ℕ) (x : epfTray B L)
    (hx : epfDualMass hm a x ≠ 0) : ∀ i, epfLen (epfTotal hm (epfRowVec x i)) ≤
      ((2:ℕ):ℝ)*2^a := by
  let z : epfVec epfR M := fun i => epfTotal hm (epfRowVec x i)
  have he (y : epfVec epfR M) : epfWave (-y) (-z) = epfWaveRow hm x y := by
    rw [epf_wave_comm]
    simp only [epfWave,epfWaveRow,z,Pi.neg_apply,neg_mul_neg]
  have h := epf_tri_dual (2^(a-5)) (-z)
  simp_rw [he] at h
  have hM : (M:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hp : (epfTri (2^(a-5)) epfR M).w (-z) ≠ 0 := by
    exact_mod_cast (show (((epfTri (2^(a-5)) epfR M).w (-z):ℝ):ℂ) ≠ 0 from
      h.trans_ne (div_ne_zero hx (pow_ne_zero _ hM)))
  have ht := epf_tri_rad _ (lt_of_le_of_ne ((epfTri _ _ _).nn _) hp.symm)
  intro i
  have hi := ht i
  rw [Pi.neg_apply,epf_len_neg] at hi
  refine hi.trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) zero_le_two

lemma epf_dual_max (hm : M ∣ L) (ha : 2^a ≤ M) (x : epfTray B L) :
    ‖epfDualMass hm a x‖ ≤ (32*M/(2:ℝ)^a)^12 := by
  have hh : 2^(a-5) ≤ M :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans ha
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,epfWaveRow,norm_prod,epf_char_norm,prod_const_one,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (epf_kernel_nn _ _)]
  rw [epf_kernel_sum M epfR (by positivity) hh]
  have he : (2:ℝ)^a ≤ 32*2^(a-5) := by
    rw [show (32:ℝ)=2^5 by norm_num,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  simp only [epfR,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M)).trans_eq (by ring)

end EPFRowsKernel

section EPFRowsTest
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

lemma epf_kernel_one (t : epfVec epfR M) : epfKernel 1 t = 1 := by
  simp [epfKernel,epfGrid_fourier]

lemma epf_focus (a : ℕ) {t : epfVec epfR M}
    (ht : epfCube (2*M/(2:ℝ)^a) t) :
    (1/4:ℝ)^12 ≤ epfKernel (2^(a-5)) t := by
  by_cases ha : a ≤ 5
  · rw [Nat.sub_eq_zero_of_le ha,pow_zero,epf_kernel_one]
    norm_num
  have he : (2:ℝ)^a = 32*2^(a-5) := by
    rw [show (32:ℝ)=2^5 by norm_num,← pow_add]
    congr 1
    omega
  conv_lhs => rw [← show Fintype.card epfR = 12 by simp [epfR]]
  refine epf_kernel_lower (by positivity) ?_ ht
  push_cast
  rw [he]
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) M]

lemma epf_dual_pair (hm : M ∣ L) (a : ℕ) (f : epfR → epfSigned (epfDeck B L))
    (g : epfSigned (epfTray B L)) :
    (epfExpand f g).val (fun x => epfDualMass hm a (epfTotals x)) =
      ∑ t : epfVec epfR M, (epfKernel (2^(a-5)) t:ℂ) *
      (((∏ i, ‖epfPattern hm (f i) (t i)‖^12:ℝ):ℂ) * epfMaskPattern hm g t) := by
  simp_rw [← epf_expand_wave]
  simp only [epfSigned.val,epfDualMass,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable def epfPlain (hm : M ∣ L) (f : epfR → epfSigned (epfDeck B L))
    (F : epfVec epfR M → ℝ) (t : epfVec epfR M) :=
  (∏ i, ‖epfPattern hm (f i) (t i)‖^12) * F t

lemma epf_dual_floor (hm : M ∣ L) (a : ℕ) (f : epfR → epfSigned (epfDeck B L))
    (g : epfSigned (epfTray B L)) (F : epfVec epfR M → ℝ)
    (hg : ∀ t, epfMaskPattern hm g t = F t) (hF : ∀ t, 0 ≤ F t)
    (S : Finset (epfVec epfR M)) (hs : ∀ t ∈ S, epfCube (2*M/(2:ℝ)^a) t) :
    (1/4:ℝ)^12 * ∑ t ∈ S, epfPlain hm f F t ≤
      ‖(epfExpand f g).val (fun x => epfDualMass hm a (epfTotals x))‖ := by
  rw [epf_dual_pair]
  simp_rw [hg,← Complex.ofReal_mul,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have he t : 0 ≤ epfPlain hm f F t :=
    mul_nonneg (prod_nonneg fun _ _ => by positivity) (hF t)
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun t ht => mul_le_mul_of_nonneg_right
    (epf_focus _ (hs _ ht)) (he t))) ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun t _ _ => mul_nonneg (epf_kernel_nn _ _) (he t))

end EPFRowsTest

section EPFRowsMoment
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {G : Type} [AddCommGroup G] {U : ℝ}

variable {hm : M ∣ L} {p : epLaw (epfDeck B L)} {z : epfVec epfR M}
    {f : epfR → epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)} {A : ℝ}

noncomputable def epfMomentScale (T : ℕ → ℝ) (M a l u : ℕ) (B : Finset ℕ) :=
  (16^Fintype.card B * epfLiftCount T a l u 2 * (128*M/(2:ℝ)^a))^12

lemma epf_moment_scale_nn (T : ℕ → ℝ) (M a l u : ℕ) (B : Finset ℕ) :
    0 ≤ epfMomentScale T M a l u B := by unfold epfMomentScale; positivity

structure epfMomentReady (B : Finset ℕ) (T : ℕ → ℝ) (a l u M L : ℕ) : Prop where
  grid : ∀ b : B, epfQ b l ∣ L
  low : a ≤ l
  high : l ≤ u
  room : 2*Fintype.card B*(2*2*2^u) ≤ M
  enough : 2^u ≤ M
  rel : epfRelation B T a l u

lemma epf_rows_moment {d : ℕ → ℕ → ℝ} (hb : epfModel B d)
    {T : ℕ → ℝ} (hr : epfMomentReady B T a l u M L)
    (hf : epfSliceData hm f p l u z) (hg : epfMaskData g l u)
    (hp : epfBox (epfLiftLaw hm p g.p) (2^l) A)
    (F : epfVec epfR M → ℝ)
    (he : ∀ t, epfMaskPattern hm g t = F t) (hF : ∀ t, 0 ≤ F t)
    (S : Finset (epfVec epfR M)) (hs : ∀ t ∈ S, epfCube (2*M/(2:ℝ)^a) t) :
    ∑ t ∈ S, epfPlain hm f F t ≤ epfMomentScale T M a l u B * A := by
  have ha : 2^a ≤ M :=
    (Nat.pow_le_pow_right (by norm_num) (hr.low.trans hr.high)).trans hr.enough
  have hh := epf_expand_ceiling hf hg hp (epfDualMass hm a) ((32*M/(2:ℝ)^a)^12) (by positivity)
    (epf_dual_max hm ha) (epf_dual_support hm a) hb hr.grid hr.high hr.room
    (by norm_num) hr.enough hr.rel
  refine le_of_mul_le_mul_left ?_ (show 0 < (1/4:ℝ)^12 by positivity)
  refine ((epf_dual_floor hm a f g F he hF S hs).trans hh).trans_eq ?_
  unfold epfMomentScale
  rw [show (128:ℝ)=4*32 by norm_num]
  simp only [mul_pow,div_pow]
  ring

end EPFRowsMoment
section EPFSlab
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {hm : M ∣ L} {f : epfSigned (epfDeck B L)}

noncomputable def epfSlab (hm : M ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L))
    (y e : ZMod M) : epfSigned (epfDeck B L) :=
  ⟨fun x => if (epfTotal hm x - y).val < 2^l then
      f.w x * stdAddChar (epfTotal hm x*e) * ((epfWt (1/2^u) y^4/16:ℝ):ℂ)
    else 0,f.p⟩

lemma epf_slab_shift (hm : M ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L))
    (y e t : ZMod M) :
    epfPattern hm (epfSlab hm l u f y e) t =
      epfPattern hm (epfSlab hm l u f y 0) (t+e) := by
  apply sum_congr rfl
  intro x _
  simp only [epfSlab,mul_zero,map_zero_eq_one,mul_one,mul_add,map_add_eq_mul]
  split <;> ring

lemma epf_val_len (x : ZMod M) : epfLen x ≤ x.val := by
  simpa only [ZMod.natCast_zmod_val] using
    (epf_len_cast (M:=M) x.val)

lemma epf_slab_nz {x : epfDeck B L} {y e : ZMod M}
    (h : (epfSlab hm l u f y e).w x ≠ 0) :
    f.w x ≠ 0 ∧ epfLen (epfTotal hm x-y) ≤ (2:ℝ)^l := by
  simp only [epfSlab] at h
  split at h
  next hx =>
    exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).1,
      (epf_val_len _).trans (by exact_mod_cast hx.le)⟩
  next => exact (h rfl).elim

lemma epf_wt_slab (hl : l ≤ u) {x : epfDeck B L} {y : ZMod M}
    (h : epfLen (epfTotal hm x-y) ≤ (2:ℝ)^l) :
    epfWt (1/2^u) y ^4/16 ≤ epfVecWt (2^u) x ^4 := by
  have he : epfWt (1/2^u) y ≤ epfVecWt (2^u) x * 2 := by
    conv_lhs => rw [show y = epfTotal hm x - (epfTotal hm x-y) by abel]
    refine (epf_wt_sub (by positivity) _ _).trans (mul_le_mul
      (epf_total_wt hm (by positivity) x) ?_ (epf_wt_pos (by positivity) _).le
      (epf_vecwt_pos (by positivity) _).le)
    refine (epf_wt_bound (by positivity)
      (h.trans (pow_le_pow_right₀ one_le_two hl))).trans_eq ?_
    field_simp
    norm_num
  rw [div_le_iff₀ (by norm_num)]
  exact (pow_le_pow_left₀ (epf_wt_pos (by positivity) _).le he 4).trans_eq (by ring)

lemma epf_slab_bound (hl : l ≤ u) (hf : epfLiftDom f 6 (2^u)) (y e : ZMod M) :
    epfLiftDom (epfSlab hm l u f y e) 2 (2^u) := by
  intro x
  rcases eq_or_ne ((epfSlab hm l u f y e).w x) 0 with hz|hz
  · rw [hz,norm_zero,zero_mul]
    exact f.p.nn _
  have hx := (epf_slab_nz hz).2
  simp only [epfSlab] at hz ⊢
  split at hz
  next hh =>
    rw [if_pos hh,norm_mul,norm_mul,epf_char_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),mul_assoc]
    refine le_trans ?_ (hf x)
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (epf_wt_slab hl hx) (sq_nonneg _)).trans_eq (by ring)) (norm_nonneg _)
  next => exact (hz rfl).elim

end EPFSlab

section EPFDemod
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {hm : M ∣ L} {f : epfSigned (epfDeck B L)}

noncomputable def epfFactor (l u : ℕ) (y : ZMod M) : ℝ :=
  16/2^l / epfWt (1/2^u) y^4

lemma epf_factor_pos (l u : ℕ) (y : ZMod M) : 0 < epfFactor l u y := by
  have hw := epf_wt_pos (a:=1/(2:ℝ)^u) (by positivity) y
  unfold epfFactor
  positivity

lemma epf_factor_eq (hm : M ∣ L) (hl : 2^l ≤ M) (u : ℕ)
    (f : epfSigned (epfDeck B L)) (y : ZMod M) (x : epfDeck B L) :
    (epfFactor l u y:ℂ) * (epfSlab hm l u f y 0).w x =
      ((epfGrid (2^l) (1:ZMod M)).w (epfTotal hm x-y):ℂ) * f.w x := by
  have hw := epf_wt_pos (a:=1/(2:ℝ)^u) (by positivity) y
  have hn : (epfWt (1/2^u) y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  rw [epfGrid_unit hl]
  simp only [epfFactor,epfSlab,mul_zero,map_zero_eq_one,mul_one]
  split <;> push_cast <;> field_simp <;> ring

lemma epf_factor_sum (hm : M ∣ L) (hl : 2^l ≤ M) (u : ℕ)
    (f : epfSigned (epfDeck B L)) (t : ZMod M) :
    epfPattern hm f t = ∑ y, (epfFactor l u y:ℂ) *
       epfPattern hm (epfSlab hm l u f y 0) t := by
  simp only [epfPattern,epfSigned.val,mul_sum,← mul_assoc,epf_factor_eq hm hl]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have he : ∑ y, (epfGrid (2^l) (1:ZMod M)).w (epfTotal hm x-y) = 1 :=
    (Equiv.sum_comp (Equiv.subLeft (epfTotal hm x)) ((epfGrid (2^l) (1:ZMod M)).w)).trans
      (epfGrid_mass (by positivity) _)
  rw [← sum_mul,← sum_mul,← Complex.ofReal_sum,he,Complex.ofReal_one,one_mul]

noncomputable def epfDemod (hm : M ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L)) (y t : ZMod M) :=
  epfPattern hm (epfSlab hm l u f y 0) t * stdAddChar (-y*t)

lemma epf_demod_mod (hm : M ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L)) (y t : ZMod M) :
    epfDemod hm l u f y t * stdAddChar (y*t) = epfPattern hm (epfSlab hm l u f y 0) t := by
  rw [epfDemod,mul_assoc,← map_add_eq_mul,← add_mul,neg_add_cancel,zero_mul,
    map_zero_eq_one,mul_one]

lemma epf_demod_norm (hm : M ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L)) (y e t : ZMod M) :
    ‖epfDemod hm l u f y (t+e)‖ = ‖epfPattern hm (epfSlab hm l u f y e) t‖ := by
  rw [epfDemod,norm_mul,epf_char_norm,mul_one,epf_slab_shift hm l u f y e t]

end EPFDemod

section EPFTilt
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {hm : M ∣ L} {f : epfSigned (epfDeck B L)}

variable {s : ℕ}

lemma epf_two_inv_one (u : ℕ) : 1/(2:ℝ)^u ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)

lemma epf_decay_dyad (M : ℕ) [NeZero M] (l : ℕ) :
    ∑ y : ZMod M, 1 / epfWt (1/2^l) y ^ 2 ≤ 4*(2:ℝ)^l := by
  refine (epf_sum_decay_sq M (by positivity) (epf_two_inv_one l)).trans_eq ?_
  field_simp

lemma epf_factor_bound (hl : l ≤ u) (hs : 6 ≤ s) (z y : ZMod M) :
    epfFactor l u y / epfWt (1/2^l) (z+y)^s ≤
      (16/2^l / epfWt (1/2^u) z^4) * (1/epfWt (1/2^l) (z+y)^2) := by
  have he : epfWt (1/2^u) z ≤ epfWt (1/2^l) (z+y) * epfWt (1/2^u) y := by
    conv_lhs => rw [show z = z+y-y by abel]
    exact (epf_wt_sub (by positivity) _ _).trans (mul_le_mul_of_nonneg_right
      (epf_wt_mono (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ one_le_two hl)) _) (epf_wt_pos (by positivity) _).le)
  have h₁ := epf_wt_pos (a:=1/(2:ℝ)^u) (by positivity) y
  have h₂ := epf_wt_pos (a:=1/(2:ℝ)^u) (by positivity) z
  have h₃ := epf_wt_pos (a:=1/(2:ℝ)^l) (by positivity) (z+y)
  have ht := pow_le_pow_right₀ (epf_wt_one (a:=1/(2:ℝ)^l) (by positivity) (z+y)) hs
  unfold epfFactor
  field_simp
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₂.le he 4)
      (sq_nonneg _)).trans ?_
  rw [mul_pow]
  exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left ht (pow_nonneg h₁.le 4))

lemma epf_factor_total (hl : l ≤ u) (hs : 6 ≤ s) (z : ZMod M) :
    ∑ y, epfFactor l u y / epfWt (1/2^l) (z+y)^s ≤ 64*2^u*epfEnv (2^u) z := by
  refine (sum_le_sum (s:=univ) (fun y _ => epf_factor_bound hl hs z y)).trans ?_
  rw [← mul_sum]
  have hw := epf_wt_pos (a:=1/(2:ℝ)^u) (by positivity) z
  have he : ∑ y, 1 / epfWt (1/2^l) (z+y) ^ 2 ≤ 4*(2:ℝ)^l :=
    (Equiv.sum_comp (Equiv.addLeft z) (fun t => 1/epfWt (1/2^l) t ^2)).trans_le
      (epf_decay_dyad M l)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  unfold epfEnv
  field_simp
  norm_num

end EPFTilt

section EPFTiltMass
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {hm : M ∣ L} {f : epfSigned (epfDeck B L)}

abbrev epfSlip (M : ℕ) := ZMod M × ZMod M × ZMod M

noncomputable def epfBillLaw (l u s h : ℕ) (H : ZMod M → ℂ) : epLaw (epfSlip M) :=
  ⟨fun i => ‖epfCoeff H i.1‖ *
      (epfFactor l u i.2.1 / epfWt (1/2^l) (i.1+i.2.1)^s) *
      (1 / epfWt (1/2^h) i.2.2 ^2), fun i => by
    have := epf_factor_pos l u i.2.1
    have := epf_wt_pos (a:=1/(2:ℝ)^l) (by positivity) (i.1+i.2.1)
    have := epf_wt_pos (a:=1/(2:ℝ)^h) (by positivity) i.2.2
    positivity⟩

lemma epf_bill_law_E (l u s h : ℕ) (H : ZMod M → ℂ) (F : ZMod M → ZMod M → ℝ) :
    (epfBillLaw l u s h H).E (fun i => F i.2.1 i.2.2) =
      ∑ z, ‖epfCoeff H z‖ * ∑ y, epfFactor l u y *
        ((∑ e, F y e / epfWt (1/2^h) e^2) / epfWt (1/2^l) (z+y)^s) := by
  simp only [epfBillLaw,epLaw.E,Fintype.sum_prod_type,mul_sum,sum_div]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => sum_congr rfl fun e _ => ?_
  ring

lemma epf_bill_law_mass {s : ℕ} (hl : l ≤ u) (hs : 6 ≤ s) (h : ℕ) (H : ZMod M → ℂ) :
    (epfBillLaw l u s h H).mass ≤
      256*2^u*2^h*epfBudget (2^u) (fun x => ‖epfCoeff H x‖) := by
  have he := epf_bill_law_E l u s h H (fun _ _ => 1)
  rw [epLaw.E_const,mul_one] at he
  rw [he,epfBudget,mul_sum]
  apply sum_le_sum
  intro z _
  have hn := epf_factor_total hl hs z
  have hh := epf_decay_dyad M h
  have hp := sum_nonneg (s:=univ) (f:=fun y => epfFactor l u y /
    epfWt (1/2^l) (z+y)^s) (fun y _ => div_nonneg
      (epf_factor_pos _ _ _).le (pow_nonneg (epf_wt_pos (by positivity) _).le _))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left
    (mul_le_mul hn hh (sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (by positivity) (epf_env_pos (by positivity) _).le))
    (norm_nonneg (epfCoeff H z))).trans_eq (by ring))
  rw [sum_mul]
  exact le_of_eq (congrArg (‖epfCoeff H z‖ * ·) (sum_congr rfl fun _ _ => by ring))

end EPFTiltMass

section EPFDemodBand
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a l u m L M : ℕ} [NeZero L] [NeZero M]
    {hm : M ∣ L} {f : epfSigned (epfDeck B L)}

lemma epf_demod_band (hm : M ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L)) (y : ZMod M) :
    epfBand (2^l) (epfDemod hm l u f y) := by
  let g := epfSlab hm l u f y 0
  let r (x : epfDeck B L) := epfTotal hm x-y
  have he : epfDemod hm l u f y = epfHat (g.push r).w := by
    funext t
    change g.val (fun x => stdAddChar (epfTotal hm x*t)) * stdAddChar (-y*t) =
      (g.push r).val (fun x => stdAddChar (x*t))
    rw [epfSigned.push_val,← epfSigned.val_mul]
    simp only [r,sub_eq_add_neg,add_mul,map_add_eq_mul]
  rw [he]
  apply epfBand.hat
  intro z hz
  simp only [epfSigned.push] at hz
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hz
  split at hx
  next hh =>
    rw [← hh]
    exact (epf_slab_nz hx).2
  next => exact (hx rfl).elim

noncomputable def epfWidthSum (B : Finset ℕ) : ℕ := (∑ b ∈ B,b) + 1

lemma epf_demod_low_band {p : ℕ → ℕ → ℝ} (hb : epfModel B p)
    (hm : M ∣ L) (i l u : ℕ) (f : epfSigned (epfDeck B L)) (y : ZMod M) :
    epfBand ((epfWidthSum B:ℝ)*2^l)
      (fun t => epfPoly B p i l t * epfDemod hm l u f y t) := by
  have he := (epf_band_poly hb i l M).mul (epf_demod_band hm l u f y)
  simpa only [epfWidthSum,Nat.cast_add,Nat.cast_sum,Nat.cast_one,add_mul,one_mul] using he

lemma epf_split_bill (hm : M ∣ L) (hl : 2^l ≤ M) (u : ℕ)
    (f : epfSigned (epfDeck B L)) (r h : ℕ)
    (L R : ZMod M → ℂ) (J : Set (ZMod M)) :
    epfBill (1:ZMod M) r h (fun t => L t * epfPattern hm f t * R t) J ≤
      ∑ z, ‖epfCoeff R z‖ * ∑ y, epfFactor l u y *
        epfBill (1:ZMod M) r h (epfMod (z+y) (fun t => L t * epfDemod hm l u f y t)) J := by
  refine (epf_bill_translate _ _ _ _ _ _).trans ?_
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he : epfMod z (fun t => L t * epfPattern hm f t) = fun t =>
      ∑ y : ZMod M, (epfFactor l u y:ℂ) *
        epfMod (z+y) (fun t => L t * epfDemod hm l u f y t) t := by
    funext t
    rw [epfMod,epf_factor_sum hm hl u f,mul_sum,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [epfMod,add_mul,map_add_eq_mul,← epf_demod_mod]
    ring
  rw [he]
  simpa only [Complex.norm_real,Real.norm_of_nonneg (epf_factor_pos _ _ _).le] using
    epf_bill_linear (1:ZMod M) r h univ (fun y : ZMod M => (epfFactor l u y:ℂ))
      (fun y => epfMod (z+y) (fun t => L t * epfDemod hm l u f y t)) J

end EPFDemodBand

section EPFTiltLow
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {f : epfSigned (epfDeck B L)}
    {p : ℕ → ℕ → ℝ} {τ : ℝ} {t r : epfG m}

noncomputable def epfRateLow (B : Finset ℕ) (τ : ℝ) (i k : ℕ) :=
  Real.exp (epfOffset B τ i) * 2^(k*B.card)

lemma epf_price_cell (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (hi : i ≤ l) (ha : a ≤ l) (hl : l ≤ m)
    (hr : epfLen (t-r) ≤ (2:ℝ)^(m-l)) :
    Real.exp (-epfPrice B p τ i l (epfAngle t)) ≤
      epfRateLow B τ i k * Real.exp (-epfPrice B p τ a l (epfAngle r)) := by
  have he := epf_price_vary hb ht ht' hk hi r (t-r)
  rw [add_sub_cancel] at he
  refine he.trans ?_
  have hw : epfW l (t-r) ≤ 2 := by
    refine (epf_wt_bound (by positivity) hr).trans_eq ?_
    conv_lhs => rw [← epf_dyad_split_r hl]
    field_simp
    norm_num
  refine (mul_le_mul (epf_price_init hb ht ht' hi ha _) (pow_le_pow_left₀
    (zero_le_one.trans (epfW_one _ _)) hw _) (pow_nonneg
      (zero_le_one.trans (epfW_one _ _)) _) (by positivity)).trans_eq ?_
  unfold epfRateLow
  ring

lemma epf_tilt_avg (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hk : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ) (hi : i ≤ l) (ha : a ≤ l) (hl : l ≤ m)
    (hs : k*B.card+2 ≤ s)
    (hr : epfLen (t-r) ≤ (2:ℝ)^(m-l))
    (hm : 2^m ∣ L) (u : ℕ) (f : epfSigned (epfDeck B L)) (y : epfG m) :
    epfAvgShift (fun x => epfPoly B p i l x * epfDemod hm l u f y x)
      (1/2^(m-l)) s t ≤ epfRateLow B τ i k * Real.exp (-epfPrice B p τ a l (epfAngle r)) *
        ∑ e, ‖epfPattern hm (epfSlab hm l u f y e) t‖ / epfWt (1/2^(m-l)) e^2 := by
  rw [epfAvgShift,mul_sum]
  apply sum_le_sum
  intro e _
  rw [norm_mul,epf_demod_norm]
  have hw := epf_wt_one (a:=1/(2:ℝ)^(m-l)) (by positivity) e
  have hh := (epf_poly_price ht B p i l (t+e)).trans (epf_price_vary hb ht ht' hk hi t e)
  rw [epfW,show (2:ℝ)^l/2^m = 1/2^(m-l) by
    conv_lhs => rw [← epf_dyad_split_r hl]
    field_simp] at hh
  have hp := hh.trans (mul_le_mul_of_nonneg_right (epf_price_cell hb ht ht' hk hi ha hl hr)
    (pow_nonneg (zero_le_one.trans hw) _))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
    (pow_nonneg (zero_le_one.trans hw) _)).trans ?_
  refine (div_le_div_of_nonneg_left (by unfold epfRateLow; positivity)
    (pow_pos (one_pos.trans_le hw) _) (pow_le_pow_right₀ hw hs)).trans_eq ?_
  rw [pow_add]
  have hw' := one_pos.trans_le hw
  field_simp

end EPFTiltLow

section EPFTiltFinal
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {f : epfSigned (epfDeck B L)}
    {p : ℕ → ℕ → ℝ} {τ : ℝ} {t r : epfG m}

structure epfLowData (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ : ℝ) (i a l u m k s : ℕ) :
    Prop where
  model : epfModel B p
  floor : 0 < τ
  bounded : τ ≤ 1
  derivative : ∀ b ∈ B, 32*(b:ℝ) ≤ k*τ
  initial : i ≤ l
  left : a ≤ l
  right : l ≤ u
  room : u ≤ m
  power : k*B.card+2 ≤ s
  decay : 6 ≤ s
  width : epfWidth (epfWidthSum B) (2*s)*2^l ≤ 2^m

noncomputable def epfShiftCost (B : Finset ℕ) (τ : ℝ) (i k s : ℕ) :=
  epfLocalCost (epfWidthSum B) s * epfRateLow B τ i k

lemma epf_shiftcost_pos (B : Finset ℕ) (τ : ℝ) (i k s : ℕ) :
    0 < epfShiftCost B τ i k s :=
  mul_pos (epf_local_pos _ _) (by unfold epfRateLow; positivity)

lemma epf_low_strip (h : epfLowData B p τ i a l u m k s)
    (hr : epfLen (t-r) ≤ (2:ℝ)^(m-l))
    {J : Set (epfG m)} (hJ : ∀ x ∈ J, epfLen (x-t) ≤ (2:ℝ)^(m-l))
    (hm : 2^m ∣ L) (f : epfSigned (epfDeck B L)) (y z : epfG m) :
    epfBill (1:epfG m) (2*s) (m-l)
      (epfMod (z+y) (fun x => epfPoly B p i l x * epfDemod hm l u f y x)) J ≤
      epfShiftCost B τ i k s * Real.exp (-epfPrice B p τ a l (epfAngle r)) *
        ((∑ e, ‖epfPattern hm (epfSlab hm l u f y e) t‖ / epfWt (1/2^(m-l)) e^2)
          / epfWt (1/2^l) (z+y)^s) := by
  have hl := h.right.trans h.room
  have he := (epf_demod_low_band h.model hm i l u f y).shift h.width hl hJ (z+y)
  have he' := epf_tilt_avg h.model h.floor h.bounded h.derivative h.initial h.left hl
    h.power hr hm u f y
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos (epf_wt_pos (by positivity) _) _)]
  refine (he.trans (mul_le_mul_of_nonneg_left he' (epf_local_pos _ _).le)).trans_eq ?_
  unfold epfShiftCost
  ring

end EPFTiltFinal

section EPFTiltBill
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {f : epfSigned (epfDeck B L)}
    {p : ℕ → ℕ → ℝ} {τ : ℝ} {t r : epfG m}

noncomputable def epfShift (hm : 2^m ∣ L) (l u : ℕ) (f : epfSigned (epfDeck B L))
    (t : epfG m) (i : epfSlip (2^m)) :=
  ‖epfPattern hm (epfSlab hm l u f i.2.1 i.2.2) t‖

lemma epf_low_bill (h : epfLowData B p τ i a l u m k s)
    (hr : epfLen (t-r) ≤ (2:ℝ)^(m-l))
    {J : Set (epfG m)} (hJ : ∀ x ∈ J, epfLen (x-t) ≤ (2:ℝ)^(m-l))
    (hm : 2^m ∣ L) (f : epfSigned (epfDeck B L)) (R : epfG m → ℂ) :
    epfBill (1:epfG m) (2*s) (m-l)
      (fun x => epfPoly B p i l x * epfPattern hm f x * R x) J ≤
      epfShiftCost B τ i k s * Real.exp (-epfPrice B p τ a l (epfAngle r)) *
      (epfBillLaw l u s (m-l) R).E (epfShift hm l u f t) := by
  have hl := Nat.pow_le_pow_right (by norm_num : 0 < 2) (h.right.trans h.room)
  refine (epf_split_bill hm hl u f _ _ _ _ _).trans ?_
  unfold epfShift
  rw [epf_bill_law_E _ _ _ _ _ (fun y e => ‖epfPattern hm (epfSlab hm l u f y e) t‖),mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_left_comm _ ‖epfCoeff R z‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm _ (epfFactor l u y)]
  exact mul_le_mul_of_nonneg_left (epf_low_strip h hr hJ hm f y z)
    (epf_factor_pos _ _ _).le

lemma epLaw.E_pow_twelve {α : Type} [Fintype α] (q : epLaw α) (F : α → ℝ)
    (h : ∀ x, 0 ≤ F x) :
    q.E F ^12 ≤ q.mass ^11 * q.E (fun x => F x ^12) := by
  rcases q.mass_nn.eq_or_lt with he|hp
  · have hh (x : α) : q.w x = 0 := (q.nn _).antisymm' ((q.w_le_mass _).trans_eq he.symm)
    simp [epLaw.E,hh]
  have h₀ (x : α) (_ : x ∈ univ) : 0 ≤ q.w x / q.mass := div_nonneg (q.nn _) hp.le
  have h₁ : ∑ x, q.w x/q.mass = 1 := by rw [← sum_div]; exact div_self hp.ne'
  have he := (convexOn_pow 12).map_sum_le h₀ h₁ (p:=F) (fun x _ => h x)
  simp only [smul_eq_mul,div_mul_eq_mul_div,← sum_div] at he
  change (q.E F/q.mass)^12 ≤ q.E (fun x => F x ^12) / q.mass at he
  rw [div_pow,div_le_div_iff₀ (by positivity) hp] at he
  exact le_of_mul_le_mul_right (he.trans_eq (by ring)) hp

end EPFTiltBill

section EPFTiltMoment
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {f : epfSigned (epfDeck B L)}
    {p : ℕ → ℕ → ℝ} {τ : ℝ} {t r : epfG m}

lemma epf_slab_slice (hm : 2^m ∣ L) (hl : l ≤ u)
    (hf : epfLiftDom f 6 (2^u)) (hh : ∀ x, f.w x ≠ 0 → epfMesh B l x)
    (z : epfR → epfSlip (2^m)) :
    epfSliceData hm (fun i => epfSlab hm l u f (z i).2.1 (z i).2.2)
      f.p l u (fun i => (z i).2.1) := by
  intro i
  exact ⟨rfl,epf_slab_bound hl hf _ _,fun x hx =>
    ⟨hh x (epf_slab_nz hx).1,(epf_slab_nz hx).2⟩⟩

lemma epf_tilt_moment {A : ℝ} {g : epfSigned (epfTray B L)}
    (hb : epfModel B p)
    {T : ℕ → ℝ} (hr : epfMomentReady B T a l u (2^m) L)
    (hf : epfLiftDom f 6 (2^u)) (hh : ∀ x, f.w x ≠ 0 → epfMesh B l x)
    (hg : epfMaskData g l u) (hp : epfBox (epfLiftLaw hm f.p g.p) (2^l) A)
    (F : epfVec epfR (2^m) → ℝ)
    (he : ∀ t, epfMaskPattern hm g t = F t) (hF : ∀ t, 0 ≤ F t)
    (S : Finset (epfVec epfR (2^m))) (hs : ∀ t ∈ S, epfCube (2*↑(2^m:ℕ)/(2:ℝ)^a) t)
    (q : epLaw (epfSlip (2^m))) :
    ∑ t ∈ S, (∏ i, q.E (fun z => epfShift hm l u f (t i) z^12)) * F t ≤
      q.mass^12 * (epfMomentScale T (2^m) a l u B * A) := by
  let Q := epLaw.tuple fun _ : epfR => q
  let P (z : epfR → epfSlip (2^m)) (i : epfR) := epfSlab hm l u f (z i).2.1 (z i).2.2
  have he' (t : epfVec epfR (2^m)) :
      (∏ i, q.E (fun z => epfShift hm l u f (t i) z^12)) * F t =
      Q.E (fun z => epfPlain hm (P z) F t) := by
    rw [← epLaw.tuple_E (fun _ : epfR => q) (fun i z => epfShift hm l u f (t i) z^12),
      ← epLaw.E_mul]
    rfl
  have hQ : Q.mass = q.mass^12 := by
    unfold Q
    rw [epLaw.tuple_mass]
    simp [epfR]
  simp_rw [he']
  rw [← epLaw.E_sum,← hQ,← Q.E_const]
  exact Q.E_mono fun z _ => epf_rows_moment hb hr (epf_slab_slice hm hr.high hf hh z)
    hg hp F he hF S hs

end EPFTiltMoment

section EPFTiltPower
open Finset AddChar ZMod
open scoped Classical ComplexConjugate

variable {B : Finset ℕ} {a i k l u m L s : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {f : epfSigned (epfDeck B L)}
    {p : ℕ → ℕ → ℝ} {τ : ℝ} {t r : epfG m}

lemma epf_tilt_power {A : ℝ} {g : epfSigned (epfTray B L)}
    (hb : epfModel B p)
    {T : ℕ → ℝ} (hr : epfMomentReady B T a l u (2^m) L)
    (hf : epfLiftDom f 6 (2^u)) (hh : ∀ x, f.w x ≠ 0 → epfMesh B l x)
    (hg : epfMaskData g l u) (hp : epfBox (epfLiftLaw hm f.p g.p) (2^l) A)
    (F : epfVec epfR (2^m) → ℝ)
    (he : ∀ t, epfMaskPattern hm g t = F t) (hF : ∀ t, 0 ≤ F t)
    (S : Finset (epfVec epfR (2^m))) (hs : ∀ t ∈ S, epfCube (2*↑(2^m:ℕ)/(2:ℝ)^a) t)
    (q : epLaw (epfSlip (2^m))) :
    ∑ t ∈ S, (∏ i, q.E (epfShift hm l u f (t i))^12) * F t ≤
      q.mass^144 * (epfMomentScale T (2^m) a l u B * A) := by
  let G := epfShift hm l u f
  have hh' := epf_tilt_moment hb hr hf hh hg hp F he hF S hs q
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hh'
    (pow_nonneg q.mass_nn 132)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hF _)
  have he' := prod_le_prod₀ (s:=univ) (fun _ _ => by positivity)
    (fun i _ => q.E_pow_twelve (G (t i)) (fun _ => norm_nonneg _))
  simp only [prod_mul_distrib,prod_const,card_univ,
    show Fintype.card epfR = 12 by simp [epfR],← pow_mul] at he'
  exact he'

end EPFTiltPower
section EPFCell
open Finset AddChar ZMod
open scoped Classical

variable {a i k l u m L s : ℕ} {x y : ℝ} {z : ℤ}

noncomputable def epfCell (u : ℕ) (x : ℝ) : ℤ := ⌈x*2^u⌉

lemma epf_cell_mem (u : ℕ) (x : ℝ) :
    (epfCell u x:ℝ)-1 < x*2^u ∧ x*2^u ≤ epfCell u x :=
  Int.ceil_eq_iff.mp rfl

lemma epf_cell_span (h : epfCell u x = epfCell u y) : |x-y| * 2^u ≤ 1 := by
  have hx := epf_cell_mem u x
  have hy := epf_cell_mem u y
  rw [h] at hx
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^u),← abs_mul,abs_le,sub_mul]
  constructor <;> linarith

lemma epf_cell_mono (hl : l ≤ u) (h : epfCell u x = epfCell u y) :
    epfCell l x = epfCell l y := by
  suffices hh : ∀ a b : ℝ, epfCell u a = epfCell u b → epfCell l a ≤ epfCell l b from
    (hh x y h).antisymm (hh y x h.symm)
  intro a b hab
  rw [epfCell,Int.ceil_le]
  have hb : b*2^u ≤ ((epfCell l b * 2^(u-l):ℤ):ℝ) := by
    push_cast
    rw [← Nat.add_sub_of_le hl,pow_add,← mul_assoc, Nat.add_sub_of_le hl]
    exact mul_le_mul_of_nonneg_right (epf_cell_mem l b).2 (by positivity)
  have he : epfCell u a ≤ epfCell l b * 2^(u-l) :=
    hab.trans_le (Int.ceil_le.mpr hb)
  have hf := (epf_cell_mem u a).2.trans (Int.cast_le.mpr he)
  push_cast at hf
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(u-l) by positivity)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hl]
  exact hf

noncomputable def epfLocation (u : ℕ) (x : epfG m) := epfCell u (epfAngle x)

lemma epf_location_iff (hu : u ≤ m) (t : epfG m) (z : ℤ) :
    epfLocation u t = z ↔
      (z-1)*2^(m-u) < t.valMinAbs ∧ t.valMinAbs ≤ z*2^(m-u) := by
  have he : epfAngle t * 2^u = (t.valMinAbs:ℝ)/2^(m-u) := by
    rw [epfAngle,← epf_dyad_split_r hu]
    field_simp
  rw [epfLocation,epfCell,Int.ceil_eq_iff,he,lt_div_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  norm_cast

lemma epf_location_close {t r : epfG m}
    (hu : u ≤ m) (h : epfLocation u t = epfLocation u r) :
    epfLen (t-r) ≤ (2:ℝ)^(m-u) := by
  have he := epf_cell_span h
  have hf : t-r = ((t.valMinAbs-r.valMinAbs:ℤ):epfG m) := by
    rw [Int.cast_sub,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs]
  rw [hf]
  refine (epf_len_zcast _).trans ?_
  rw [epfAngle,epfAngle,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^m)] at he
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^u by positivity)
  rw [mul_comm ((2:ℝ)^(m-u)),epf_dyad_split_r hu]
  rw [div_mul_eq_mul_div,div_le_one (by positivity)] at he
  exact he

end EPFCell

section EPFCellRange
open Finset AddChar ZMod
open scoped Classical

variable {a i k l u m L s : ℕ} {x y : ℝ} {z : ℤ}

lemma epf_cell_range (hu : 0 < u) (hv : u ≤ m) (t : epfG m) :
    -(2:ℤ)^(u-1) < epfLocation u t ∧ epfLocation u t ≤ 2^(u-1) := by
  have he := (epf_location_iff hv t _).mp rfl
  have hf := ZMod.valMinAbs_mem_Ioc t
  change -(↑(2^m:ℕ):ℤ) < t.valMinAbs*2 ∧ t.valMinAbs*2 ≤ ↑(2^m:ℕ) at hf
  push_cast at hf
  have hg : (2:ℤ)^m = 2^(u-1)*2^(m-u)*2 := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  rw [hg] at hf
  have hp : (0:ℤ) < 2^(m-u) := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ hp.le
    rw [neg_mul]
    linarith
  have h : (epfLocation u t-1) < (2:ℤ)^(u-1) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith
  omega

noncomputable def epfDraw (m u : ℕ) (z : ℤ) (i : Fin (2^(m-u))) : epfG m :=
  ((z*2^(m-u)-i.val:ℤ) : epfG m)

lemma epf_draw_value (hu : 0 < u) (hv : u ≤ m)
    (t : epfG m) (i : Fin (2^(m-u))) :
    (epfDraw m u (epfLocation u t) i).valMinAbs =
      epfLocation u t*2^(m-u)-i.val := by
  have hi : (i.val:ℤ) < 2^(m-u) := by exact_mod_cast i.isLt
  have hi' : (0:ℤ) ≤ i.val := by positivity
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl,?_⟩
  have hr := epf_cell_range hu hv t
  have hp : (0:ℤ) < 2^(m-u) := by positivity
  have hn := mul_le_mul_of_nonneg_right hr.2 hp.le
  have hn' := mul_le_mul_of_nonneg_right
    (show -(2:ℤ)^(u-1) ≤ epfLocation u t-1 by omega) hp.le
  rw [Set.mem_Ioc,Nat.cast_pow,Nat.cast_ofNat]
  have hg : (2:ℤ)^m = 2^(u-1)*2^(m-u)*2 := by
    rw [← pow_add,← pow_succ]
    congr 1
    omega
  rw [hg]
  constructor <;> linarith

lemma epf_draw_location (hu : 0 < u) (hv : u ≤ m) (t : epfG m) (i : Fin (2^(m-u))) :
    epfLocation u (epfDraw m u (epfLocation u t) i) = epfLocation u t := by
  rw [epf_location_iff hv,epf_draw_value hu hv]
  have hi : (i.val:ℤ) < 2^(m-u) := by exact_mod_cast i.isLt
  constructor <;> linarith [Int.natCast_nonneg i.val]

lemma epf_draw_injective (hu : 0 < u) (hv : u ≤ m) (t : epfG m) :
    Function.Injective (epfDraw m u (epfLocation u t)) := by
  intro i j h
  have he := congrArg ZMod.valMinAbs h
  rw [epf_draw_value hu hv,epf_draw_value hu hv] at he
  omega

end EPFCellRange

section EPFKraft
open Finset
open scoped Classical

variable {α : Type} [Fintype α] {m u : ℕ}

noncomputable def epfCells (u : ℕ) (x : epfVec epfR (2^m)) : epfR → ℤ :=
  fun i => epfLocation u (x i)

noncomputable def epfMassOn (u : ℕ) (F : epfVec epfR (2^m) → ℝ) (z : epfR → ℤ) :=
  ∑ t ∈ univ.filter (fun t => epfCells u t=z), F t

lemma epf_mass_on_lower (hu : 0 < u) (hv : u ≤ m)
    (F : epfVec epfR (2^m) → ℝ) (hF : ∀ t, 0 ≤ F t)
    (x : epfVec epfR (2^m)) (C : ℝ)
    (hh : ∀ t, epfCells u t = epfCells u x → C ≤ F t) :
    ((2:ℝ)^(m-u))^12 * C ≤ epfMassOn u F (epfCells u x) := by
  let T (a : epfR → Fin (2^(m-u))) : epfVec epfR (2^m) :=
    fun i => epfDraw m u (epfLocation u (x i)) (a i)
  have he (a) : epfCells u (T a) = epfCells u x :=
    funext fun _ => epf_draw_location hu hv _ _
  have hi : Function.Injective T := by
    intro a b hab
    exact funext fun i => epf_draw_injective hu hv _ (congrFun hab i)
  have hc : ((univ.image T).card:ℝ) = ((2:ℝ)^(m-u))^12 := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card epfR = 12 by simp [epfR]]
    norm_cast
  rw [← hc,← nsmul_eq_mul,← sum_const]
  refine le_trans (b:=∑ t ∈ univ.image T, F t) ?_ ?_
  · apply sum_le_sum
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact hh _ (he _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hF t)
  intro t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  exact mem_filter.mpr ⟨mem_univ _,he a⟩

lemma epf_mass_on_total (u : ℕ) (F : epfVec epfR (2^m) → ℝ) (hF : ∀ t, 0 ≤ F t)
    (Z : Finset (epfR → ℤ)) :
    ∑ z ∈ Z, epfMassOn u F z ≤ ∑ t, F t := by
  simp only [epfMassOn,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact hF _

end EPFKraft

section EPFIID
open Finset
open scoped Classical

variable {α β ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

noncomputable def epLaw.copies (p : epLaw α) (ι : Type) [Fintype ι] : epLaw (ι → α) :=
  epLaw.tuple fun _ => p

lemma epLaw.copies_mass (p : epLaw α) (ι : Type) [Fintype ι] [DecidableEq ι]
    (hp : p.mass = 1) : (p.copies ι).mass = 1 := by
  rw [copies,tuple_mass]
  simp [hp]

lemma epLaw.copies_pos (p : epLaw α) (x : ι → α) :
    0 < (p.copies ι).w x ↔ ∀ i, 0 < p.w (x i) := epLaw.tuple_pos _ _

lemma epLaw.copies_atom (p : epLaw α) (X : α → β) [Fintype β] (z : ι → β) :
    (p.copies ι).atom (fun x i => X (x i)) z = ∏ i, p.atom X (z i) := by
  have he := epLaw.tuple_push (fun _ : ι => p) (fun _ => X)
  exact congrArg (fun q => q.w z) he.symm

lemma epLaw.copies_E (p : epLaw α) (hp : p.mass = 1) (i : ι) (f : α → ℝ) :
    (p.copies ι).E (fun x => f (x i)) = p.E f := by
  let F (j : ι) (a : α) := if i=j then f a else 1
  have hx (x : ι → α) : ∏ j, F j (x j) = f (x i) := by simp [F]
  have hy (j : ι) : p.E (F j) = if i=j then p.E f else 1 := by
    by_cases h : i=j
    · simp [F,h]
    · simp [F,h,p.E_const,hp]
  have he := epLaw.tuple_E (fun _ : ι => p) F
  simpa only [hx,hy,prod_ite_eq,mem_univ,ite_true,copies] using he

lemma epLaw.copies_sum (p : epLaw α) (hp : p.mass = 1) (ι : Type)
    [Fintype ι] [DecidableEq ι] (f : α → ℝ) :
    (p.copies ι).E (fun x => ∑ i, f (x i)) = (Fintype.card ι:ℝ) * p.E f := by
  rw [epLaw.E_sum (p.copies ι) (univ : Finset ι) (fun i x => f (x i))]
  simp only [p.copies_E hp,sum_const,nsmul_eq_mul,card_univ]

lemma epLaw.copies_H (p : epLaw α) (hp : p.mass = 1)
    (ι : Type) [Fintype ι] [DecidableEq ι] (X : α → β) :
    (p.copies ι).H (fun x i => X (x i)) = (Fintype.card ι:ℝ) * p.H X := by
  have he (z : ι → β) : (p.copies ι).atom (fun x i => X (x i)) z = ∏ i, p.atom X (z i) := by
    simp only [atom,mass,slice,copies,tuple]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro x _
    split
    next h => simp [show ∀ i, X (x i) = z i from congrFun h]
    next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm
  rw [H,H,← p.copies_sum hp]
  apply epLaw.E_congr
  intro x hx
  rw [he,Real.log_prod (fun i _ =>
    (p.atom_pos X ((p.copies_pos x).mp hx i)).ne'),p.copies_mass ι hp,hp]
  simp [sum_neg_distrib]

end EPFIID
