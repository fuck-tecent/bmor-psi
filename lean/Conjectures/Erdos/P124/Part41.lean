import Conjectures.Erdos.P124.Part40
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPDBoost
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

noncomputable def epdBoost (u v : ℕ) (g : ↥(epdFreq (v-u)) → ℂ) (x : ℝ) :=
  ∑ k : ↥(epdFreq (v-u)),g k * epfUnit ((k.val:ℝ)*x)

def epdBoosts (C A : ℝ) :=
  ∀ (u v : ℕ) (z : ℝ),∃ g : ↥(epdFreq (v-u)) → ℂ,
    (∀ k, ‖g k‖ ≤ Real.exp (A-epgWidth u v)) ∧ ∀ x : ℝ,
      ∃ y : ℝ, 0 ≤ y ∧ epdBoost u v g x=(y:ℂ) ∧
        ((∃ j : ℤ, |x-z-j| *2^(v-u) ≤ C) → 1 ≤ y)

lemma epd_boosts (hf : epdFejer) (C : ℝ) (hc : 1 ≤ C) : ∃ A : ℝ,epdBoosts C A := by
  obtain ⟨A,hA,h⟩ := hf C hc
  refine ⟨Real.log A,?_⟩
  intro u v z
  obtain ⟨g,hg,hx⟩ := h (v-u) z
  refine ⟨fun k => g k,fun k => ?_,fun x => ?_⟩
  · rw [Real.exp_sub,Real.exp_log (lt_of_lt_of_le zero_lt_one hA),epd_width_exp]
    exact hg k k.2
  obtain ⟨y,hy,he,ht⟩ := hx x
  refine ⟨y,hy,?_,ht⟩
  rw [← he,epdBoost,← sum_attach (epdFreq (v-u)) (fun k => g k * epfUnit (k*x)),
    attach_eq_univ]

lemma epd_radix_close (hb : epfModel B p) (hu : u ≤ v) (b : B)
    {x y : ℝ} (h : |x-y| * 2^v ≤ K) :
    |(epfQ b u:ℝ)*x-(epfQ b u:ℝ)*y| * 2^(v-u) ≤ epdRadSum B * K := by
  have hh := (epfQ_lt_real (hb.radix _ b.2) u).le.trans
    (mul_le_mul_of_nonneg_right (epd_rad_sum_ge _) (by positivity))
  rw [← mul_sub,abs_mul,Nat.abs_cast,mul_assoc]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  rw [mul_assoc,← mul_assoc (2^u:ℝ),mul_comm (2^u:ℝ),mul_assoc,epd_width_mul hu]
  exact mul_le_mul_of_nonneg_left h (epd_rad_sum_pos _)

lemma epd_angle_close (hv : v ≤ N)
    {x y : ℝ} (h : |x-y| * 2^N ≤ 1) : |x-y| * 2^v ≤ 1 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hv) (abs_nonneg _)).trans h

lemma epd_scalar_close (hv : v ≤ N) {x z : epfR → ℝ}
    (ht : epfSTag c v x=epfSTag c v y) (hz : ∀ i,|z i-x i| *2^N ≤ 1) :
    |epgScalar c z - epgScalar c y| *2^v ≤ 1+epdCoef c := by
  have hh := epd_floor_span (u:=v) (x:=epgScalar c x) (y:=epgScalar c y) ht
  apply (mul_le_mul_of_nonneg_right
    (abs_sub_le (epgScalar c z) (epgScalar c x) (epgScalar c y)) (by positivity)).trans
  rw [add_mul,add_comm]
  apply add_le_add hh
  rw [epgScalar,epgScalar,← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul,Nat.abs_cast,mul_assoc]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (epd_angle_close hv (hz i))

end EPDBoost

section EPDTick
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_template_close (hb : epfModel B p) (hu : u ≤ v) (hv : v ≤ N)
    (c : epfR → ℕ) {x z : epfR → ℝ}
    (ht : epgTemplate B u v x=epgTemplate B u v y)
    (hz : ∀ i, |z i-x i| *2^N ≤ 1) (e : epfR × B) :
    ∃ j : ℤ, |(epfQ e.2 u:ℝ)*z e.1-(epfQ e.2 u:ℝ)*y e.1-j| *2^(v-u) ≤
      1+epdRadius B c := by
  let a := (epfQ e.2 u:ℝ)*x e.1
  let b := (epfQ e.2 u:ℝ)*y e.1
  let t := (epfQ e.2 u:ℝ)*z e.1
  have hh : |Int.fract a-Int.fract b| *2^(v-u) ≤ 1 :=
    epd_floor_span (u:=v-u) (congrFun (congrFun ht e.2) e.1)
  have he : |t-a| * 2^(v-u) ≤ epdRadius B c :=
    (epd_radix_close hb hu e.2 (epd_angle_close hv (hz e.1))).trans
      ((mul_one _).le.trans (epd_rad_sum_le _ _))
  refine ⟨⌊a⌋-⌊b⌋,?_⟩
  change |t-b-((⌊a⌋-⌊b⌋:ℤ):ℝ)| *2^(v-u) ≤ _
  rw [Int.cast_sub,show t-b-((⌊a⌋:ℝ)-⌊b⌋)=Int.fract a-Int.fract b+(t-a) by unfold Int.fract;ring]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
    ((add_mul _ _ _).le.trans (add_le_add hh he))

noncomputable def epdTickC (g : epfR × B → ↥(epdFreq (v-u)) → ℂ) (x : epdTicks B u v) :=
  ∏ e,g e (x e)

lemma epd_tick_kernel (g : epfR × B → ↥(epdFreq (v-u)) → ℂ) (y : epfR → ℝ) :
    epdKernel u (@epdTick B u v) (epdTickC g) y =
      ∏ e : epfR × B,epdBoost u v (g e) ((epfQ e.2 u:ℝ)*y e.1) := by
  rw [epdKernel]
  simp only [epdBoost]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun x _ => by
    rw [prod_mul_distrib,Fintype.prod_prod_type
      (fun e : epfR × B => epfUnit (((x e).val:ℝ)*((epfQ e.2 u:ℝ)*y e.1)))]
    rfl

lemma epd_tick_cap (ht : epfTriple B p d τ)
    (g : epfR × B → ↥(epdFreq (v-u)) → ℂ)
    (hg : ∀ e k,‖g e k‖ ≤ Real.exp (A-epgWidth u v)) (x : epdTicks B u v) :
    ‖epdTickC g x‖ ≤ Real.exp (36*A)*epdTickWt x := by
  rw [epdTickC,norm_prod,epdTickWt,← Real.exp_add]
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e _ => hg e (x e))).trans_eq
  rw [prod_const,card_univ,show Fintype.card (epfR × B) = 36 by
    rw [Fintype.card_prod,epd_base_card ht];rfl,← Real.exp_nat_mul,Nat.cast_ofNat]
  exact congrArg Real.exp (by ring)

end EPDTick

section EPDInactive
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_tick_batch (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hu : u ≤ v) (hv : v ≤ N)
    (h : epdBoosts (1+epdRadius B c) A) :
    epdBatch c R (epgTemplate B u v) u v N (@epdTick B u v) epdTickWt (36*A) := by
  intro y _
  let Y := fun (z : epfR → ℝ) (e : epfR × B) => (epfQ e.2 u:ℝ)*z e.1
  choose g hg hh using fun e => h u v (Y y e)
  choose F hf he hw using hh
  have hwave (z : epfR → ℝ) :
      epdKernel u (@epdTick B u v) (epdTickC g) z =
        ((∏ e,F e (Y z e):ℝ):ℂ) := by
    rw [epd_tick_kernel,Complex.ofReal_prod]
    exact prod_congr rfl fun e _ => he _ _
  refine ⟨epdTickC g,epd_tick_cap ht g hg,
    fun z => ⟨_,prod_nonneg (fun e _ => hf _ _),hwave z⟩,?_⟩
  intro x _ _ ht' z hz
  rw [hwave,Complex.ofReal_re]
  exact one_le_prod₀ (fun e _ => hw _ _ (epd_template_close hb hu hv c ht' hz e))

lemma epd_kernel_zero (B : Finset ℕ) (u : ℕ) (y : epfR → ℝ) :
    epdKernel (B:=B) u (fun _ : Unit => 0) (fun _ => 1) y = 1 := by
  simp [epdKernel,epdTone,epf_unit_zero]

lemma epd_batch_zero (c : epfR → ℕ) (R : ℝ → Prop) (B : Finset ℕ) (u v N : ℕ) :
    epdBatch (B:=B) c R (fun _ => ()) u v N (fun _ : Unit => 0) (fun _ => 1) 0 := by
  intro y _
  refine ⟨fun _ => 1,fun _ => by simp,fun x => ⟨1,zero_le_one,by simp [epd_kernel_zero]⟩,?_⟩
  intro x _ _ _ z _
  simp [epd_kernel_zero]

lemma epd_zero_offer (h : epdStation hm B p u v N W A C f)
    (he : epdInstall B A C ≤ E) (c : epfR → ℕ) :
    epdOffer hm B p W c (fun _ => True) u v N (E+200*epgWidth u v) := by
  have hb : epdBound (B:=B) u v (fun _ : Unit => 0) C :=
    fun _ _ => by simp [mul_nonneg h.pos (show 0 ≤ (2:ℝ)^v by positivity)]
  refine epd_offer h (epd_bins_plain c _ h.start) hb (fun _ => zero_le_one)
    (epd_frame_zero h.model u v) (epd_batch_zero c _ _ _ _ _) ?_
  linarith only [he,epf_width_nn u v]

lemma epd_hash_offer (ht : epfTriple B p d τ)
    (h : epdStation hm B p u v N W A (epdRadius B c) f)
    (hf : epdBoosts (1+epdRadius B c) D)
    (hs : epdSlab B p u v (H+(δ-1)*epgWidth u v)) (hh : epdHashAt B p τ c δ C)
    (he : C+epdInstall B A (epdRadius B c)+144*H+36*D ≤ E)
    (hδ : 1010*δ ≤ ε) (hη : 0 < η) (hη' : η ≤ δ)
    (hr : ∀ x,R x → epgFees B p τ η u v X Y Z x) :
    epdOffer hm B p W c R u v N (E+(epdInactive B X+ε)*epgWidth u v) := by
  refine epd_offer h (epd_bins_hash ht hh h.start hη hr)
    (epd_radius_tick h.model h.start c) (fun _ => (Real.exp_pos _).le)
    (epd_tick_frame h.model hs) (epd_tick_batch h.model ht h.start h.stop hf) ?_
  have hw := epf_width_nn u v
  have he' : 864*η+δ+144*δ ≤ ε := by linarith only [hδ,hη,hη']
  linarith only [he,mul_le_mul_of_nonneg_right he' hw]

end EPDInactive

section EPDStrips
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_digit_wave (aux : Bool) (b n : ℕ) (x : ℝ) :
    ∑ y : Fin n → epgMaskDigit aux b,(epgMaskWt y:ℂ)*epfUnit ((epgMaskTotal y:ℝ)*x) =
      (Real.exp (-epgMaskRow (epgMask aux) b n x):ℂ) := by
  rw [epgMaskRow,← sum_neg_distrib,Real.exp_sum,
    ← Fin.prod_univ_eq_prod_range (fun j => Real.exp (- -Real.log (epgMask aux b ((b:ℝ)^j*x)))),
    Complex.ofReal_prod]
  simp only [neg_neg,Real.exp_log (epg_mask_pos _ _ _),epg_mask_wave]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro y _
  rw [epgMaskWt,Complex.ofReal_prod,epgMaskTotal,Int.cast_sum,sum_mul,epg_unit_sum,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  rw [mul_comm ((b:ℝ)^i.val) (epgMaskValue (y i)),mul_assoc]

noncomputable def epdMaskValue (B : Finset ℕ) (u v : ℕ) (y : epfR → ℝ) :=
  ∑ i : epfR, ∑ b : B, epgMaskRow (epgMask (epdAux i)) b (epdN u v b)
    ((epfQ b u:ℝ)*y i)

def epdRawMask (x : epdStrips B u v) (e : epfR × B) : ℤ := epgMaskTotal (x e.1 e.2)

lemma epd_raw_wave (u v : ℕ) (B : Finset ℕ) (y : epfR → ℝ) :
    ∑ x : epdStrips B u v, (epdMaskWeight x:ℂ) * epdTone u (epdRawMask x) y =
      (Real.exp (-epdMaskValue B u v y):ℂ) := by
  rw [epdMaskValue,← sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod]
  simp only [← sum_neg_distrib,Real.exp_sum,Complex.ofReal_prod,← epd_digit_wave]
  simp_rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  simp only [epdMaskWeight,Complex.ofReal_prod,epdTone,epdRawMask,prod_mul_distrib]

end EPDStrips

section EPDMainWave
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_translate_wave (ht : epfTriple B p d τ) (u : ℕ) (k : ℤ)
    (c : epfR → ℕ) (y : epfR → ℝ) :
    epdTone u (epdTranslate (B:=B) d c k) y =
      epfUnit ((k:ℝ)*((epfQ d u:ℝ)*epgScalar c y)) := by
  let r : B := ⟨d,by rw [ht.radices];simp⟩
  rw [epdTone,epgScalar,mul_sum,mul_sum,epg_unit_sum]
  apply prod_congr rfl
  intro i _
  rw [prod_eq_single r]
  · simp only [epdTranslate,show r.val=d by rfl,ite_true,Int.cast_mul,Int.cast_natCast]
    congr 1
    ring
  · intro b _ hh
    have hh' : b.val ≠ d := fun h => hh (Subtype.ext h)
    simp [epdTranslate,hh',epf_unit_zero]
  · simp

lemma epd_moved_wave (ht : epfTriple B p d τ)
    (c : epfR → ℕ) (x : epdMarks B u v) (y : epfR → ℝ) :
    epdTone u (epdMove d c x) y = epdTone u (epdRawMask x.1) y *
      epfUnit ((x.2.val:ℝ)*((epfQ d u:ℝ)*epgScalar c y)) := by
  rw [← epd_translate_wave ht]
  simp only [epdTone,epdMove,Int.cast_add,add_mul,epf_unit_add,prod_mul_distrib,epdRawMask]

noncomputable def epdMainC (J : ℝ) (g : ↥(epdFreq (v-u)) → ℂ) (x : epdMarks B u v) :=
  (Real.exp J:ℂ) * (epdMaskWeight x.1:ℂ) * g x.2

lemma epd_main_kernel (ht : epfTriple B p d τ) (c : epfR → ℕ)
    (J : ℝ) (g : ↥(epdFreq (v-u)) → ℂ) (y : epfR → ℝ) :
    epdKernel u (@epdMove B u v d c) (epdMainC J g) y =
      (Real.exp (J-epdMaskValue B u v y):ℂ) *
        epdBoost u v g ((epfQ d u:ℝ)*epgScalar c y) := by
  rw [epdKernel,Fintype.sum_prod_type,sub_eq_add_neg,Real.exp_add,
    Complex.ofReal_mul,← epd_raw_wave,mul_sum,epdBoost,sum_mul]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [epdMainC,epd_moved_wave ht]
  ring

lemma epd_main_cap (g : ↥(epdFreq (v-u)) → ℂ)
    (hg : ∀ k,‖g k‖ ≤ Real.exp (A-epgWidth u v)) (J : ℝ) (x : epdMarks B u v) :
    ‖epdMainC J g x‖ ≤ Real.exp (A+J)*epdMainWt x := by
  rw [epdMainC,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_real,Real.norm_of_nonneg (epd_mask_weight_pos _)]
  apply (mul_le_mul_of_nonneg_left (hg x.2)
    (mul_nonneg (Real.exp_pos _).le (epd_mask_weight_pos _))).trans_eq
  rw [epdMainWt,sub_eq_add_neg,Real.exp_add,Real.exp_add]
  ring

end EPDMainWave

section EPDFees
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_row_var (aux : Bool) {b n : ℕ} (hb : 1 < b) (x y : ℝ) :
    epgMaskRow (epgMask aux) b n x - epgMaskRow (epgMask aux) b n y ≤
      epgLip aux b * ((b:ℝ)^n * |x-y|) := by
  rw [epgMaskRow,epgMaskRow,← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n,epgLip aux b*((b:ℝ)^j * |x-y|) := by
      refine sum_le_sum (fun j _ => ?_)
      rw [neg_sub_neg,abs_sub_comm]
      have h := epg_mask_log aux b ((b:ℝ)^j*y) ((b:ℝ)^j*x)
      rwa [← mul_sub,abs_mul,abs_pow,Nat.abs_cast] at h
    _ ≤ _ := by
      rw [← mul_sum,← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (epg_geom_sum hb n) (abs_nonneg _)) (sum_nonneg (fun _ _ => by positivity))

lemma epd_cut_var (hb : epfModel B p) (hu : u ≤ v) (hv : v ≤ N)
    (aux : Bool) (b : B) {x z : ℝ} (hz : |z-x| * 2^N ≤ 1) :
    epgMaskRow (epgMask aux) b (epdN u v b) ((epfQ b u:ℝ)*z) -
      epgMaskRow (epgMask aux) b (epdN u v b) ((epfQ b u:ℝ)*x) ≤
        epgLip aux b * b.val := by
  apply (epd_row_var aux (hb.radix _ b.2) _ _).trans
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ epgLip aux b from
    sum_nonneg (fun _ _ => by positivity))
  rw [← mul_sub,abs_mul,Nat.abs_cast,← mul_assoc,mul_comm _ (epfQ b u:ℝ),
    epdN,← epfQ_ratio_real b.val hu]
  apply (mul_le_mul_of_nonneg_right (epfQ_lt_real (hb.radix _ b.2) v).le (abs_nonneg _)).trans
  rw [mul_assoc,mul_comm (2^v:ℝ)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (epd_angle_close hv hz)

noncomputable def epdLips (B : Finset ℕ) :=
  ∑ i : epfR, ∑ b : B, epgLip (epdAux i) b*b.val

noncomputable def epdCharges (B : Finset ℕ) (Y Z : ℕ → ℝ) :=
  11*(∑ b∈B,Y b)+(∑ b∈B,Z b)

noncomputable def epdMaskBudget (B : Finset ℕ) (u v : ℕ) (Y Z : ℕ → ℝ) (η : ℝ) :=
  epdLips B + (epdCharges B Y Z + 36*η)*epgWidth u v

lemma epd_cut_fee (hb : epfModel B p) (hu : u ≤ v) (hv : v ≤ N)
    (aux : Bool) (b : B) {x z : ℝ} (hz : |z-x| * 2^N ≤ 1)
    (hf : epgFees B p τ η u v X Y Z x) :
    epgMaskRow (epgMask aux) b (epdN u v b) ((epfQ b u:ℝ)*z) ≤
      epgLip aux b * b.val + ((if aux then Z b else Y b)*epgWidth u v + η*epgWidth u v) := by
  have hh : epgMaskRow (epgMask aux) b (epdN u v b) ((epfQ b u:ℝ)*x)
      - (if aux then Z b else Y b)*epgWidth u v ≤ η*epgWidth u v := by
    cases aux
    · exact (abs_le.mp (hf _ b.2).2.1).2
    · exact (abs_le.mp (hf _ b.2).2.2).2
  linarith only [hh,epd_cut_var hb hu hv aux b hz]

end EPDFees

section EPDBill
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_row_bill (ht : epfTriple B p d τ) (u v : ℕ) (Y Z : ℕ → ℝ) (η : ℝ) :
    (∑ i : epfR, ∑ b : B, ((if epdAux i then Z b else Y b)*epgWidth u v+η*epgWidth u v)) =
      (epdCharges B Y Z + 36*η)*epgWidth u v := by
  rw [epd_sum_aux (fun aux => ∑ b : B,
    ((if aux then Z b else Y b)*epgWidth u v+η*epgWidth u v))]
  simp only [Bool.false_eq_true,ite_false,ite_true,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,epd_base_card ht,← sum_mul,Nat.cast_ofNat]
  simp only [Finset.univ_eq_attach,
    Finset.sum_attach B Z,Finset.sum_attach B Y,epdCharges]
  ring

lemma epd_mask_budget (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hu : u ≤ v) (hv : v ≤ N)
    (hf : ∀ i,epgFees B p τ η u v X Y Z (y i)) {z : epfR → ℝ}
    (hz : ∀ i, |z i-y i| * 2^N ≤ 1) :
    epdMaskValue B u v z ≤ epdMaskBudget B u v Y Z η := by
  rw [epdMaskBudget,epdLips,← epd_row_bill ht,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  exact sum_le_sum (fun b _ => epd_cut_fee hb hu hv (epdAux i) b (hz i) (hf i))

lemma epd_main_batch (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hu : u ≤ v) (hv : v ≤ N)
    (h : epdBoosts (1+epdRadius B c) A)
    (hr : ∀ x,R x → epgFees B p τ η u v X Y Z x) :
    epdBatch c R (fun _ => ()) u v N (@epdMove B u v d c) epdMainWt
      (A+epdMaskBudget B u v Y Z η) := by
  intro y _
  let M := epdMaskBudget B u v Y Z η
  let F := fun z => (epfQ d u:ℝ)*epgScalar c z
  obtain ⟨g,hg,hg'⟩ := h u v (F y)
  refine ⟨epdMainC M g,epd_main_cap g hg M,?_,?_⟩
  · intro z
    obtain ⟨a,ha,he,_⟩ := hg' (F z)
    refine ⟨Real.exp (M-epdMaskValue B u v z)*a,mul_nonneg (Real.exp_pos _).le ha,?_⟩
    rw [epd_main_kernel ht,Complex.ofReal_mul]
    exact congrArg (_ * ·) he
  intro x hx ht' _ z hz
  have hn := epd_mask_budget hb ht hu hv (fun i => hr _ (hx i)) hz
  obtain ⟨a,_,he,ha⟩ := hg' (F z)
  rw [epd_main_kernel ht,he,← Complex.ofReal_mul,Complex.ofReal_re]
  apply one_le_mul_of_one_le_of_one_le (Real.one_le_exp (sub_nonneg.mpr hn))
  apply ha
  refine ⟨0,?_⟩
  rw [Int.cast_zero,sub_zero]
  let r : B := ⟨d,by rw [ht.radices];simp⟩
  exact (epd_radix_close hb hu r (epd_scalar_close hv ht' hz)).trans
    (le_add_of_nonneg_left zero_le_one)

end EPDBill

section EPDActive
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_active_offer (ht : epfTriple B p d τ)
    (h : epdStation hm B p u v N W A (epdRadius B c) f)
    (hf : epdBoosts (1+epdRadius B c) D)
    (hs : epdFrame B p u v (@epdMove B u v d c) epdMainWt
        (H-epdLiftRate d δ * epgWidth u v))
    (he : epdInstall B A (epdRadius B c)+H+D+epdLips B ≤ E)
    (hδ : 1010*δ ≤ ε) (hη : 0 < η) (hη' : η ≤ δ)
    (hr : ∀ x,R x → epgFees B p τ η u v X Y Z x) :
    epdOffer hm B p W c R u v N (E+(epdActive B d Y Z+ε)*epgWidth u v) := by
  refine epd_offer h (epd_bins_plain c R h.start)
    (epd_radius_main h.model ht h.start c)
    (P:=epdMainWt) (fun _ => mul_nonneg (epd_mask_weight_pos _) (Real.exp_pos _).le)
    hs (epd_main_batch h.model ht h.start h.stop hf hr) ?_
  have hw := epf_width_nn u v
  have he' : 36*η+12*δ ≤ ε := by linarith only [hδ,hη,hη']
  unfold epdLiftRate epdActive epdMaskBudget epdCharges
  linarith only [he,mul_le_mul_of_nonneg_right he' hw]

lemma epd_pad (a b c d : ℝ) :
    ∃ U : ℕ,1 ≤ U ∧ a ≤ U ∧ b ≤ U ∧ c ≤ U ∧ d ≤ U := by
  obtain ⟨U,hU⟩ := exists_nat_gt (max 1 (max a (max b (max c d))))
  have h := hU.le
  simp only [max_le_iff] at h
  exact ⟨U,by exact_mod_cast h.1,h.2⟩

lemma epd_install_limit (B : Finset ℕ) {U : ℕ} (h : 4*epdSize B C ≤ U)
    (_hC : 0 ≤ C) (h' : U*2^N ≤ 2^m) (hv : v ≤ N) :
    4*(epdSize B C*2^v) ≤ (2:ℝ)^m := by
  rw [← mul_assoc]
  apply le_trans _ (show (U:ℝ)*2^N ≤ (2:ℝ)^m by exact_mod_cast h')
  exact mul_le_mul h (pow_le_pow_right₀ one_le_two hv) (by positivity) (Nat.cast_nonneg _)

end EPDActive

section EPDFinish
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_high (hb : epfModel B p) (ht : epfTriple B p d τ) (hl : epgLift B p d)
    (hc : epdChannel B p) (hf : epdFejer) : epdHigh B p d τ := by
  intro ε hε
  let δ := ε/1010
  have hd : 0 < δ := by dsimp [δ];positivity
  have hd' : 1010*δ ≤ ε := by dsimp [δ];linarith
  obtain ⟨A,hA,hf₀⟩ := hc
  obtain ⟨H,hH⟩ := epd_slab hb ht hd
  obtain ⟨K,hK⟩ := epd_main_frame hb ht hl hd
  refine ⟨δ,hd,?_⟩
  intro c hc C _ hh
  let r := epdRadius B c
  have hr : 0 ≤ r := epd_radius_nonneg B c
  obtain ⟨D,hD⟩ := epd_boosts hf (1+r) (le_add_of_nonneg_right hr)
  let F := epdInstall B (Real.log A) r
  obtain ⟨U,hU,hM,hF,ha,hi⟩ := epd_pad (4*epdSize B r) F (F+K+D+epdLips B) (C+F+144*H+36*D)
  refine ⟨U,hU,?_⟩
  intro m L u v N _ hm hu' _ hu hv W hw
  obtain ⟨f,hf₁,hf₂⟩ := hf₀ hm hu hv
  have hs : epdStation hm B p u v N W (Real.log A) r f := by
    refine ⟨hb,hu,hv,hw,hr,epd_install_limit _ hM hr hu' hv,hf₁,?_⟩
    intro G
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hA)]
    exact hf₂ G
  refine ⟨epd_zero_offer hs hF c,?_⟩
  intro η hη hη' X Y Z R hR
  exact ⟨epd_active_offer ht hs hD (hK hu hc) ha hd' hη hη' hR,
    epd_hash_offer ht hs hD (hH hu) hh hi hd' hη hη' hR⟩

end EPDFinish
section EPFTripReady
open Finset
open scoped Classical

lemma epf_trip_ready
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {d : ℕ} {τ : ℝ}
    (hb : epfModel B p) (ht : epfTriple B p d τ) (hc : epfClockCover B)
    (hh : epgHash B p τ) (ha : epgAtlas B p τ) (hl : epgLift B p d)
    (i : ℕ) (A : ℕ → ℝ) (hA : epfMeans A) (he : epfTrials B p i A) :
    epfTripChain B i A d :=
  epf_trip_with_high epd_high hb ht hc hh ha hl i A hA he

end EPFTripReady

section EPSignedClose
open Finset Filter
open scoped Pointwise

theorem ep_suffices_cover
    (hc : ∀ {B : Finset ℕ} {p : ℕ → ℕ → ℝ}, epfModel B p → epfClockCover B)
    (k : ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k :=
  ep_all_conditional hc epf_trip_ready k D hd hs hg

end EPSignedClose

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

noncomputable def ecRound (b t : ℕ) (x y : ℝ) :=
  epfRound (epfQ b t*x) - epfRound (epfQ b t*y)

def ecPow (b u v : ℕ) := b^(epfQIdx b v - epfQIdx b u)

noncomputable def ecJump (b u v : ℕ) (x y : ℝ) :=
  ecRound b v x y - (ecPow b u v:ℤ)*ecRound b u x y

lemma ecPow_same (b u : ℕ) : ecPow b u u = 1 := by simp [ecPow]

lemma ecPow_pos (hb : 2 ≤ b) (u v : ℕ) : 0 < ecPow b u v := by
  unfold ecPow
  positivity

lemma ecPow_mul (b : ℕ) (ht : t ≤ u) (hu : u ≤ v) :
    ecPow b t u * ecPow b u v = ecPow b t v := by
  unfold ecPow
  rw [←pow_add]
  exact congrArg (b^·) (by have := epfQIdx_mono b ht; have := epfQIdx_mono b hu; omega)

lemma ecPow_bound (hb : 2 ≤ b) (hu : u ≤ v) :
    ecPow b u v ≤ b*2^(v-u) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos u)
  rw [mul_left_comm (2^u) b,←pow_add,Nat.add_sub_of_le hu]
  apply (Nat.mul_le_mul_right _ (epfQ_ge hb u)).trans
  rw [ecPow,←epfQ_ratio b hu]
  exact (epfQ_lt hb v).le

lemma ecRound_eq (hb : 2 ≤ b) (hu : u ≤ v)
    (he : ∀ i, u ≤ epfTime b i → epfTime b i < v → epfDigit b i x = epfDigit b i y) :
    ecRound b v x y = (ecPow b u v:ℤ)*ecRound b u x y := by
  simp only [ecRound,ecPow,epfQ_real,Nat.cast_pow]
  exact epfDigit_transport (epfQIdx_mono b hu)
    (fun i hi hi' => he i ((epfQIdx_le_time hb).mp hi) ((epfTime_lt_QIdx hb).mp hi'))

lemma ecRound_sub (b t : ℕ) (x y : ℝ) :
    |(epfQ b t:ℝ)*(x-y)-ecRound b t x y| ≤ 1 := by
  rw [ecRound,←epfRem_sub]
  exact (abs_sub _ _).trans (by linarith [epfRem_bound b t x,epfRem_bound b t y])

lemma ecJump_arch (b : ℕ) (hu : u ≤ v) (x y : ℝ) :
    esArch (ecJump b u v x y) ≤ 1 + (ecPow b u v:ℝ) := by
  let P := (ecPow b u v:ℝ)
  have he : (epfQ b v:ℝ) = epfQ b u * P := by
    unfold P ecPow
    exact_mod_cast epfQ_ratio b hu
  have hh : (ecJump b u v x y:ℝ) =
      P*((epfQ b u:ℝ)*(x-y)-ecRound b u x y) -
        ((epfQ b v:ℝ)*(x-y)-ecRound b v x y) := by
    rw [ecJump,Int.cast_sub,Int.cast_mul,Int.cast_natCast,he]
    unfold P
    ring
  rw [esArch_val,hh]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by unfold P; positivity : 0 ≤ P),add_comm (1:ℝ)]
  exact add_le_add (mul_le_of_le_one_right (by unfold P; positivity)
    (ecRound_sub _ _ _ _)) (ecRound_sub _ _ _ _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

def ecRep (φ : Option ν → AbsoluteValue ℤ ℝ) (σ : Type) [Fintype σ]
    (K d w : ℕ) (z : ℤ) : Prop :=
  ∃ f : σ → ℤ, egSmall φ K d w f ∧ ∑ i, f i = z

variable {σ : Type} [Fintype σ] {d : ℕ} {l o : ℤ}

lemma ecRep_zero (φ : Option ν → AbsoluteValue ℤ ℝ) (σ : Type) [Fintype σ]
    (K d w : ℕ) : ecRep φ σ K d w 0 := by
  refine ⟨fun _ => 0,⟨fun i => ?_,fun i => ?_⟩,by simp⟩
  · simp
  simp [egBill]

lemma ecRep_neg (hc : ecRep φ σ K d w l) : ecRep φ σ K d w (-l) := by
  obtain ⟨f,hf,rfl⟩ := hc
  refine ⟨fun i => -f i,⟨fun i => ?_,fun i => ?_⟩,by simp⟩
  · simpa using hf.1 i
  simpa [egBill] using hf.2 i

lemma ecRep_abs (hc : ecRep φ σ K d w l) : ecRep φ σ K d w (l.natAbs:ℤ) := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 l with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact ecRep_neg hc

lemma ecRep_mul (hc : ecRep φ σ K d w l) (hc' : ecRep φ σ K d w o) :
    ecRep φ (σ × σ) (K+K) (d+d) w (l*o) := by
  obtain ⟨f,hf,rfl⟩ := hc
  obtain ⟨g,hg,rfl⟩ := hc'
  refine ⟨_,egSmall_mul hf hg,?_⟩
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]

lemma ecRep_cons (hc : ecRep φ (Fin M) K d w l) (ha : esArch o ≤ (2:ℝ)^(K*w))
    (hb : egBill φ o ≤ (2:ℝ)^(d*w)) : ecRep φ (Fin (M+1)) K d w (o+l) := by
  obtain ⟨f,hf,rfl⟩ := hc
  refine ⟨Fin.cons o f,⟨?_,?_⟩,by simp [Fin.sum_univ_succ]⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ha
    | succ i => exact hf.1 i
  intro j
  cases j using Fin.cases with
  | zero => exact hb
  | succ i => exact hf.2 i

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

lemma ecPow_le (hb : 2 ≤ b) (hb' : b ≤ s) (hu : u ≤ v) (hv : v-u ≤ K*s) :
    1+ecPow b u v ≤ 2^((K+1)*s) := by
  have hh : b+1 ≤ 2^s := (show b+1 ≤ 2^b from Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by decide) hb')
  rw [Nat.add_mul,one_mul,pow_add,mul_comm (2^(K*s))]
  apply le_trans _ (Nat.mul_le_mul hh (Nat.pow_le_pow_right (by decide) hv))
  rw [add_mul,one_mul]
  have := ecPow_bound hb hu
  have := Nat.two_pow_pos (v-u)
  omega

lemma ecJump_small (hb : 2 ≤ b) (hb' : b ≤ s) (hu : u ≤ v) (hv : v-u ≤ s) :
    esArch (ecJump b u v x y) ≤ (2:ℝ)^(2*s) := by
  apply (ecJump_arch b hu x y).trans
  exact_mod_cast ecPow_le hb hb' hu (by simpa using hv : v-u ≤ 1*s)

lemma ecJump_cons (hp : esPlaces φ) (hb : 2 ≤ b) (hb' : b ≤ s) (hf : egBill φ b = 1)
    (hu : u ≤ v) (hv : v-u ≤ s) (hv' : v ≤ w) (hw : w-v ≤ K*s)
    (hc : ecRep φ (Fin M) (K+3) 2 s (ecJump b v w x y)) :
    ecRep φ (Fin (M+1)) (K+3) 2 s (ecJump b u w x y) := by
  have he : ecJump b u w x y =
      (ecPow b v w:ℤ)*ecJump b u v x y + ecJump b v w x y := by
    rw [ecJump,ecJump,ecJump,←ecPow_mul b hu hv',Nat.cast_mul]
    ring
  have h1 := ecJump_small (x:=x) (y:=y) hb hb' hu hv
  rw [he]
  apply ecRep_cons hc
  · rw [AbsoluteValue.map_mul,esArch_natAbs,Int.natAbs_natCast,
      show (K+3)*s=(K+1)*s+2*s by ring,pow_add]
    apply mul_le_mul _ h1 (esArch.nonneg _) (by positivity)
    have h2 := ecPow_le hb hb' hv' hw
    exact_mod_cast (show ecPow b v w ≤ 2^((K+1)*s) by omega)
  rw [egBill_mul,ecPow,egBill_power hf,one_mul]
  exact (egBill_le hp _).trans h1

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

def ecRich (S : Finset ℕ) (u v s M : ℕ) : Prop :=
  ∃ U : Finset ℕ, U ⊆ S ∧ (∀ t ∈ U, u ≤ t ∧ t < v) ∧
    (∀ t ∈ U, ∀ w ∈ U, t < w → t+s ≤ w) ∧ M ≤ U.card

lemma ecRich_zero (S : Finset ℕ) (u v s : ℕ) : ecRich S u v s 0 :=
  ⟨∅,empty_subset _,by simp,by simp,by simp⟩

lemma ecRich_add (hs : 0 < s) (ht : t ∈ S) (hu : u ≤ t) (hv : t < v)
    (hr : ecRich S (min (t+s) v) v s M) : ecRich S u v s (M+1) := by
  obtain ⟨U,hU,hUV,hsep,hcard⟩ := hr
  have hn : t ∉ U := by
    intro ht'
    have := hUV t ht'
    omega
  refine ⟨insert t U,insert_subset ht hU,?_,?_,by rw [card_insert_of_notMem hn];omega⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨hu,hv⟩
    have := hUV j hj
    omega
  intro j hj k hk hjk
  rcases mem_insert.mp hj with rfl|hj₁ <;> rcases mem_insert.mp hk with rfl|hk₁
  · omega
  · have := hUV k hk₁
    omega
  · have := hUV j hj₁
    omega
  exact hsep _ hj₁ _ hk₁ hjk

lemma ecGroups (hp : esPlaces φ) (hb : 2 ≤ b) (hb' : b ≤ s) (hf : egBill φ b = 1)
    (hu : u ≤ v) (hv : v-u ≤ K*s)
    (he : ∀ i, u ≤ epfTime b i → epfTime b i < v → epfTime b i ∉ S →
      epfDigit b i x = epfDigit b i y) (hr : ¬ecRich S u v s M) :
    ecRep φ (Fin M) (K+3) 2 s (ecJump b u v x y) := by
  induction M generalizing u with
  | zero => exact False.elim (hr (ecRich_zero _ _ _ _))
  | succ M ih =>
    let U := S.filter fun t => u ≤ t ∧ t < v
    by_cases hn : U.Nonempty
    · let t := U.min' hn
      obtain ⟨ht,hu',hv'⟩ := mem_filter.mp (U.min'_mem hn)
      have hh : ecRound b t x y = (ecPow b u t:ℤ)*ecRound b u x y := by
        apply ecRound_eq hb hu'
        intro i hi hi'
        apply he i hi (hi'.trans hv')
        intro h
        exact hi'.not_ge (U.min'_le _ (mem_filter.mpr ⟨h,hi,hi'.trans hv'⟩))
      let w := min (t+s) v
      have hw : t ≤ w := le_min (Nat.le_add_right _ _) hv'.le
      have hw' : w ≤ v := min_le_right _ _
      have hnext : ecRep φ (Fin M) (K+3) 2 s (ecJump b w v x y) :=
        ih hw' (by omega) (fun i hi => he i ((hu'.trans hw).trans hi))
          (fun h => hr (ecRich_add (by omega) ht hu' hv' h))
      have h1 : ecJump b u v x y = ecJump b t v x y := by
        rw [ecJump,ecJump,hh,←ecPow_mul b hu' hv'.le,Nat.cast_mul]
        ring
      rw [h1]
      exact ecJump_cons hp hb hb' hf hw (by unfold w;omega) hw' (by omega) hnext
    have hh : ecRound b v x y = (ecPow b u v:ℤ)*ecRound b u x y := by
      apply ecRound_eq hb hu
      exact fun i hi hi' => he i hi hi' (fun h => hn ⟨_,mem_filter.mpr ⟨h,hi,hi'⟩⟩)
    rw [ecJump,hh,sub_self]
    exact ecRep_zero _ _ _ _ _

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

def ecRay (b t v : ℕ) (S : Finset ℕ) (x y : ℝ) : Prop :=
  ecRound b t x y = 0 ∧
  ∀ i, t ≤ epfTime b i → epfTime b i < v → epfTime b i ∉ S →
    epfDigit b i x = epfDigit b i y

def ecBurst (a b C t v : ℕ) (S : Finset ℕ) : Prop :=
  ∃ x y : ℝ, (2:ℝ)^t*|x-y| ≤ 1 ∧ 1 ≤ (2:ℝ)^(t+C)*|x-y| ∧
    ecRay a t v S x y ∧ ecRay b t v S x y

lemma ecRay_rep (hp : esPlaces φ) (hb : 2 ≤ b) (hb' : b ≤ s) (hf : egBill φ b = 1)
    (hx : ecRay b t v S x y) (hv : t+K*s ≤ v) (hr : ¬ecRich S t (t+K*s) s M) :
    ecRep φ (Fin M) (K+3) 2 s ((ecRound b (t+K*s) x y).natAbs:ℤ) := by
  have hh := ecGroups hp hb hb' hf (Nat.le_add_right t (K*s)) (by omega : t+K*s-t ≤ K*s)
    (fun i hi hi' => hx.2 i hi (hi'.trans_le hv)) hr
  rw [ecJump,hx.1,mul_zero,sub_zero] at hh
  exact ecRep_abs hh

lemma ecRay_err (hb : 2 ≤ b) (hx : ecRay b t v S x y)
    (hl : 1 ≤ (2:ℝ)^(t+C)*|x-y|) (hw : w ≤ R) (hv : t+R ≤ v)
    (hs : ∀ i ∈ S, t+w ≤ i → t+R ≤ i) (hk : k+2+C ≤ R) :
    let q := epfQ b (t+w)
    let z := (ecRound b (t+w) x y).natAbs
    0 < z ∧ (2:ℝ)^(k+2)*|q*|x-y|-(z:ℝ)| ≤ q*|x-y| := by
  intro q z
  have he := epfRem_close hb (Nat.add_le_add_left hw t)
    (fun i hi hi' => hx.2 i (by omega) (hi'.trans_le hv) (fun h => hi'.not_ge (hs _ h hi)))
  rw [epfRem_sub] at he
  have h1 : |q*|x-y|-(z:ℝ)| ≤ |q*(x-y)-ecRound b (t+w) x y| := by
    simpa only [abs_mul,Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs,z] using
      abs_abs_sub_abs_le_abs_sub (q*(x-y)) (ecRound b (t+w) x y:ℝ)
  have h2 : (2:ℝ)^(k+2)*|q*|x-y|-(z:ℝ)| ≤ q*|x-y| := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(t+C) by positivity)
    rw [←mul_assoc,←pow_add]
    apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : t+C+(k+2) ≤ t+R)) h1 (abs_nonneg _) (by positivity)).trans
    apply he.trans
    exact (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) q) hl).trans_eq (by ring)
  refine ⟨?_,h2⟩
  have hq : 0 < q := epfQ_pos hb _
  have hz : 0 < |x-y| := pos_of_mul_pos_right (by linarith : 0 < (2:ℝ)^(t+C)*|x-y|)
    (by positivity)
  have h3 := epfNear_half h2
  exact Nat.cast_pos.mp (show (0:ℝ) < z by
    linarith only [h3,show (0:ℝ) < q*|x-y| by positivity,le_abs_self (q*|x-y|-(z:ℝ))])

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

lemma ecRay_near (hb : 2 ≤ b) (hb' : 2*b ≤ 2^D)
    (hx : ecRay b t v S x y)
    (hu : (2:ℝ)^t*|x-y| ≤ 1) (hl : 1 ≤ (2:ℝ)^(t+C)*|x-y|) (hw : w ≤ R)
    (hv : t+R ≤ v) (hs : ∀ i ∈ S, t+w ≤ i → t+R ≤ i) (hk : k+2+C ≤ R) :
    epfNear (epfQ b (t+w)) |x-y| (w+D) k := by
  obtain ⟨hp,he⟩ := ecRay_err hb hx hl hw hv hs hk
  refine ⟨_,hp,?_,he⟩
  let z := (ecRound b (t+w) x y).natAbs
  have hh : (z:ℝ) ≤ 2*epfQ b (t+w)*|x-y| := by
    have h1 := epfNear_half he
    linarith only [h1,neg_le_abs (epfQ b (t+w)*|x-y|-(z:ℝ)),
      show (0:ℝ) ≤ epfQ b (t+w)*|x-y| by positivity]
  have h2 := epfQ_lt_real hb (t+w)
  rw [pow_add] at h2
  have h3 : 2*(b:ℝ) ≤ 2^D := by exact_mod_cast hb'
  have h4 : 2*(epfQ b (t+w):ℝ)*|x-y| ≤ 2^(w+D) := by
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right h2.le (abs_nonneg (x-y)),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (b:ℝ)*2^w by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2:ℝ)^w by positivity)]
  exact_mod_cast hh.trans h4

lemma ecWitness (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : 2*a ≤ 2^D) (hb' : 2*b ≤ 2^D)
    (hx : ecBurst a b C t v S) (hw : w ≤ R) (hv : t+R ≤ v)
    (hs : ∀ i ∈ S, t+w ≤ i → t+R ≤ i) (hk : k+2+C ≤ R) :
    epfPairWitness a b (t+w) (w+D) k := by
  obtain ⟨x,y,hu,hl,h1,h2⟩ := hx
  exact epfNear_pair (ecRay_near ha ha' h1 hu hl hw hv hs hk)
    (ecRay_near hb hb' h2 hu hl hw hv hs hk)

def ecNarrow (φ : Option ν → AbsoluteValue ℤ ℝ) (M K s a b t k : ℕ) : Prop :=
  ∃ X Y : ℕ, 0 < X ∧ 0 < Y ∧ ecRep φ (Fin M) (K+3) 2 s X ∧
    ecRep φ (Fin M) (K+3) 2 s Y ∧
    2^k * Nat.dist (epfQ a t*Y) (epfQ b t*X) ≤ epfQ a t*Y

lemma ecNarrow_of (hp : esPlaces φ) (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a ≤ s) (hb' : b ≤ s)
    (hf : egBill φ a = 1) (hg : egBill φ b = 1) (hx : ecBurst a b C t v S)
    (hv : t+K*s ≤ v) (hr : ¬ecRich S t (t+K*s) s M) (hk : k+2+C ≤ K*s) :
    ecNarrow φ M K s a b (t+K*s) k := by
  obtain ⟨x,y,_,hl,h1,h2⟩ := hx
  obtain ⟨hx',hX⟩ := ecRay_err ha h1 hl le_rfl hv (by simp) hk
  obtain ⟨hy',hY⟩ := ecRay_err hb h2 hl le_rfl hv (by simp) hk
  exact ⟨_,_,hx',hy',ecRay_rep hp ha ha' hf h1 hv hr,ecRay_rep hp hb hb' hg h2 hv hr,
    epfNear_ratio hX hY⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

lemma ecPairNat {U V : ℕ} (h : 2^(k+2)*Nat.dist U V ≤ U+V) :
    2^k*Nat.dist U V ≤ U := by
  have h1 : V ≤ U+Nat.dist U V := by unfold Nat.dist; omega
  have h2 := Nat.le_mul_of_pos_left (Nat.dist U V) (Nat.two_pow_pos k)
  rw [pow_add] at h
  linarith

lemma ecPairReal {U V : ℕ} (h : 2^k*Nat.dist U V ≤ U) :
    (2:ℝ)^k * esArch ((U:ℤ)-V) ≤ esArch (U:ℤ) := by
  have hh : (2:ℝ)^k * (Nat.dist U V:ℝ) ≤ U := by exact_mod_cast h
  rw [epfNat_dist_real] at hh
  rw [esArch_val,esArch_val,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Nat.abs_cast]
  exact hh

def ecAgree (φ : Option ν → AbsoluteValue ℤ ℝ) (M K s A D k : ℕ) : Prop :=
  ∃ x y : Fin M × Fin M → ℤ, egSmall φ (K+3+(K+3)) 4 s x ∧
    egSmall φ (K+3+(K+3)) 4 s y ∧
    (A:ℤ)*(∑ i,x i) ≠ 0 ∧
    (2:ℝ)^k * esArch ((A:ℤ)*(∑ i,x i)-(D:ℤ)*(∑ i,y i)) ≤
      esArch ((A:ℤ)*(∑ i,x i))

lemma ecAgree_of (ha : 2 ≤ a) (hu : u ≤ v)
    (hx : ecNarrow φ M K s a b u (k+2)) (hy : ecNarrow φ M K s a b v (k+2)) :
    ecAgree φ M K s (ecPow a u v) (ecPow b u v) k := by
  obtain ⟨x,y,hx,_,hx',hy',h1⟩ := hx
  obtain ⟨X,Y,_,hY,hX',hY',h2⟩ := hy
  rw [epfQ_ratio a hu,epfQ_ratio b hu] at h2
  have he := ecPairReal (ecPairNat (epfPair_cross (epfQ_pos ha u) h1 h2))
  obtain ⟨f,hf,hf'⟩ := ecRep_mul hx' hY'
  obtain ⟨g,hg,hg'⟩ := ecRep_mul hX' hy'
  refine ⟨f,g,hf,hg,?_,?_⟩
  · rw [hf']
    have := ecPow_pos ha u v
    positivity
  rw [hf',hg',mul_comm (ecPow a u v:ℤ),mul_comm (ecPow b u v:ℤ)]
  simp only [Nat.cast_mul] at he
  exact he

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

lemma ecPlain_pow (ha : 2 ≤ a) (ha' : a ≤ s) (hu : u ≤ v) (hv : v-u ≤ L*s) :
    ecPow a u v ≤ 2^((L+1)*s) :=
  (Nat.le_add_left _ _).trans (ecPow_le ha ha' hu hv)

lemma ecPlain (hp : esPlaces φ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j)
    (hf : egBill φ a = 1) (hg : egBill φ b = 1) (M K r : ℕ) :
    ∃ E : ℕ, r ≤ E ∧ ∀ᶠ s in atTop, ∀ u v : ℕ,
      2^E*s ≤ v-u → v-u ≤ 2^(E+1)*s →
      ecAgree φ M K s (ecPow a u v) (ecPow b u v) ((8*(M*M)+2)*s) → False := by
  obtain ⟨C,hC,hc⟩ := elDistinct ha hb hi
  let d := K+3+(K+3)+2
  let E := a*(C*d+2)+r
  refine ⟨E,Nat.le_add_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,
    egJoin_impossible hp (K+3+(K+3)) 4 (2^(E+1)+1) (Fin M × Fin M)] with
    s hs hs' hj u v h1 h2 h3
  have h4 : 0 < 2^E*s := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have huv : u ≤ v := by omega
  have h5 := (Nat.mul_le_mul_right s (show a*(C*d+2) ≤ 2^E from
    (show a*(C*d+2) ≤ E by unfold E;omega).trans Nat.lt_two_pow_self.le)).trans
    (h1.trans (epfQIdx_diff_lower ha huv))
  have h6 : (C*d+2)*s ≤ epfQIdx a v - epfQIdx a u+1 := by
    rw [mul_assoc] at h5
    exact Nat.le_of_mul_le_mul_left h5 (by omega)
  have h7 : C*(d*s) < (epfQIdx a v-epfQIdx a u)+(epfQIdx b v-epfQIdx b u) := by
    linarith only [h6,ha,hs,Nat.zero_le (epfQIdx b v-epfQIdx b u)]
  obtain ⟨x,y,hx,hy,hz,hxy⟩ := h3
  apply hj _ _ (egBill_power hf _) (egBill_power hg _) (ecPlain_pow ha hs huv h2)
    (ecPlain_pow hb hs' huv h2) (fun p q => hc _ _ _ p q h7) x y hx hy hz
  simpa only [ecPow,Fintype.card_prod,Fintype.card_fin,
    show 2*(M*M)*4=8*(M*M) by ring] using hxy

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

lemma ecRich_s (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j)
    (C M z : ℕ) (hz : 8*(M*M)+3 ≤ 2^z) :
    ∃ E : ℕ, z ≤ E ∧ ∀ᶠ s in atTop, ∀ t u v : ℕ, ∀ S T : Finset ℕ,
      2^E*s ≤ u-t → u-t ≤ 2^(E+1)*s → u+2^z*s ≤ v →
      ecBurst a b C t v S → ecBurst a b C u v T →
      ecRich S t (t+2^z*s) s M ∨ ecRich T u (u+2^z*s) s M := by
  obtain ⟨P,hP,hf,hg⟩ := egPlaces_exists ha hb
  obtain ⟨E,hE,he⟩ := ecPlain (esQPlaces P hP) ha hb hi hf hg M (2^z) z
  refine ⟨E,hE,?_⟩
  filter_upwards [he,eventually_ge_atTop (a+b+C+4)] with s h1 hs t u v S T htu h2 hv ht hu
  have hp : 0 < 2^E*s := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hk : (8*(M*M)+2)*s+2+2+C ≤ 2^z*s := by
    linarith [Nat.mul_le_mul_right s hz]
  by_contra! h
  have h3 := ecNarrow_of (esQPlaces P hP) ha hb (by omega) (by omega) hf hg ht
    (by omega : t+2^z*s ≤ v) h.1 hk
  have h4 := ecNarrow_of (esQPlaces P hP) ha hb (by omega) (by omega) hf hg hu hv h.2 hk
  exact h1 (t+2^z*s) (u+2^z*s) (by omega) (by omega) (ecAgree_of ha (by omega) h3 h4)

lemma ecRich_dispute (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j)
    (C M z : ℕ) (hz : 8*(M*M)+3 ≤ 2^z) :
    ∃ E J : ℕ, z ≤ E ∧ E ≤ J ∧ ∀ j ≥ J, ∀ t u v : ℕ, ∀ S T : Finset ℕ,
      2^j ≤ u-t → u-t ≤ 2^(j+1) → u+2^j ≤ v →
      ecBurst a b C t v S → ecBurst a b C u v T →
      ecRich S t (t+2^z*2^(j-E)) (2^(j-E)) M ∨
      ecRich T u (u+2^z*2^(j-E)) (2^(j-E)) M := by
  obtain ⟨E,hE,he⟩ := ecRich_s ha hb hi C M z hz
  obtain ⟨p,hp⟩ := eventually_atTop.1 he
  refine ⟨E,E+p,hE,Nat.le_add_right _ _,?_⟩
  intro j hj t u v S T h1 h2 h3 ht hu
  have he' : 2^E * 2^(j-E) = 2^j := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  apply hp _ ((show p ≤ j-E by omega).trans Nat.lt_two_pow_self.le) t u v S T _ _ _ ht hu
  · rwa [he']
  · rw [←pow_add,show E+1+(j-E)=j+1 by omega]
    exact h2
  exact le_trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hE)).trans_eq he') _) h3

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

lemma ecMass_ge (ht : t ∈ S) (hu : u ∈ S) (h : t+2^i ≤ u) :
    1 ≤ ∑ j ∈ epfStrip S t u, epfGapMass S i j := by
  by_cases hh : ∃ j ∈ epfStrip S t u, 2^i ≤ epfGapLen S j
  · obtain ⟨j,hj,hj'⟩ := hh
    apply le_trans _ (Finset.single_le_sum (f:=epfGapMass S i)
      (fun j _ => by unfold epfGapMass;positivity) hj)
    rw [epfGapMass,le_min_iff]
    exact ⟨le_rfl,(one_le_div (by positivity)).mpr (by exact_mod_cast hj')⟩
  push Not at hh
  have he (j) (hj : j ∈ epfStrip S t u) :
      epfGapMass S i j = (epfGapLen S j:ℝ)/2^i :=
    min_eq_right ((div_le_one (by positivity)).mpr (by exact_mod_cast (hh j hj).le))
  rw [Finset.sum_congr rfl he,←Finset.sum_div,one_le_div (by positivity),←Nat.cast_sum,
    epfStrip_total ht hu ((Nat.le_add_right _ _).trans h)]
  exact_mod_cast (show 2^i ≤ u-t by have := Nat.two_pow_pos i; omega)

lemma ecMass_le (ht : t ∈ S) (hu : u ∈ S) (h : t ≤ u) (hh : u ≤ t+2^i) :
    ∑ j ∈ epfStrip S t u, epfGapMass S (i+1) j ≤ 1/2 := by
  apply le_trans (b:=∑ j ∈ epfStrip S t u, (epfGapLen S j:ℝ)/2^(i+1))
  · exact Finset.sum_le_sum fun _ _ => min_le_right _ _
  rw [←Finset.sum_div,←Nat.cast_sum,epfStrip_total ht hu h,pow_succ]
  have h1 : (↑(u-t:ℕ):ℝ) ≤ 2^i := by exact_mod_cast (show u-t ≤ 2^i by omega)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

noncomputable def ecCharge (S : Finset ℕ) (i d j : ℕ) :=
  epfGapMass S i j - epfGapMass S (i+(d+1)) j

lemma ecCharge_nonneg (S : Finset ℕ) (i d j : ℕ) : 0 ≤ ecCharge S i d j :=
  sub_nonneg.mpr (epfGapMass_mono _ _ (by omega))

lemma ecCharge_strip (ht : t ∈ S) (hu : u ∈ S) (h : t+2^i ≤ u) (hh : u ≤ t+2^d*2^i) :
    1 ≤ 2*(∑ j ∈ epfStrip S t u, ecCharge S i d j) := by
  rw [mul_comm (2^d),←pow_add] at hh
  unfold ecCharge
  rw [Finset.sum_sub_distrib,←add_assoc]
  linarith only [ecMass_ge ht hu h,ecMass_le ht hu ((Nat.le_add_right _ _).trans h) hh]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

lemma ecCharge_add (h : t ≤ u) (h' : u ≤ v) (i d : ℕ) :
    (∑ j ∈ epfStrip S t u, ecCharge S i d j) + ∑ j ∈ epfStrip S u v, ecCharge S i d j =
      ∑ j ∈ epfStrip S t v, ecCharge S i d j := by
  have hd : Disjoint (epfStrip S t u) (epfStrip S u v) := by
    rw [Finset.disjoint_left]
    exact fun _ h1 h2 => (mem_filter.mp h2).2.1.not_ge (mem_filter.mp h1).2.2
  rw [←Finset.sum_union hd]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [epfStrip,mem_union,mem_filter]
  grind

lemma ecCharge_grow (h : u ≤ v) (S : Finset ℕ) (i d t : ℕ) :
    ∑ j ∈ epfStrip S t u, ecCharge S i d j ≤
      ∑ j ∈ epfStrip S t v, ecCharge S i d j := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => ecCharge_nonneg _ _ _ _)
  intro j hj
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨h0,h1,h2.trans h⟩

lemma ecCharge_card (hU : U ⊆ S) (hv : v ≤ t+2^d*2^i)
    (ht : ∀ j ∈ U, t ≤ j ∧ j ≤ v)
    (hs : ∀ j ∈ U, ∀ k ∈ U, j < k → j+2^i ≤ k) :
    (U.card:ℝ) ≤ 1 + 2*(∑ j ∈ epfStrip S t v, ecCharge S i d j) := by
  induction U using Finset.strongInductionOn generalizing v with
  | _ U ih =>
    by_cases hc : U.card ≤ 1
    · exact (show (U.card:ℝ) ≤ 1 by exact_mod_cast hc).trans
        (le_add_of_nonneg_right (by
          exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ecCharge_nonneg _ _ _ _)))
    have hn : U.Nonempty := card_pos.mp (by omega)
    let w := U.max' hn
    have hw : w ∈ U := U.max'_mem hn
    let V := U.erase w
    have he : U.card = V.card+1 := (card_erase_add_one hw).symm
    have hV : V ⊆ U := erase_subset _ _
    have hn' : V.Nonempty := card_pos.mp (by omega)
    let u := V.max' hn'
    have hu : u ∈ V := V.max'_mem hn'
    have h1 := ht _ (hV hu)
    have h2 := ht _ hw
    have h3 := ih V (erase_ssubset hw) (hV.trans hU) (h1.2.trans hv)
      (fun j hj => ⟨(ht _ (hV hj)).1,V.le_max' j hj⟩)
      (fun j hj k hk => hs _ (hV hj) _ (hV hk))
    have h4 := hs _ (hV hu) _ hw
      (lt_of_le_of_ne (U.le_max' _ (hV hu)) (mem_erase.mp hu).1)
    have h5 := ecCharge_strip (i:=i) (d:=d) (hU (hV hu)) (hU hw) h4
      (h2.2.trans (hv.trans (Nat.add_le_add_right h1.1 _)))
    have h6 := ecCharge_add (S:=S) h1.1 (show u ≤ w from U.le_max' _ (hV hu)) i d
    have h7 := ecCharge_grow h2.2 S i d t
    rw [he,Nat.cast_add,Nat.cast_one]
    linarith only [h3,h5,h6,h7]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

lemma ecCharge_one (hr : ∀ t ∈ U, ecRich S t (t+2^d*2^i) (2^i) (M+1))
    (hs : ∀ t ∈ U, ∀ u ∈ U, t < u → t+2^d*2^i ≤ u) :
    (M:ℝ)*U.card ≤ 4*(epfGapTotal S i-epfGapTotal S (i+(d+1))) := by
  let r := 2^d*2^i
  have hh (t) (ht : t ∈ U) :
      (M:ℝ) ≤ 2*(∑ j ∈ epfStrip S t (t+2*r), ecCharge S i d j) := by
    obtain ⟨V,hV,hv,hsep,hcard⟩ := hr t ht
    have hc := ecCharge_card hV (le_refl (t+r)) (fun j hj => ⟨(hv j hj).1,(hv j hj).2.le⟩) hsep
    have hg := ecCharge_grow (show t+r ≤ t+2*r by omega) S i d t
    linarith only [hc,hg,show (M:ℝ)+1 ≤ V.card by exact_mod_cast hcard]
  have h := Finset.sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← Finset.mul_sum] at h
  have h' := epfStrip_mass (W:=S) hs (ecCharge S i d) (ecCharge_nonneg S i d)
  unfold epfGapTotal
  rw [← Finset.sum_sub_distrib]
  unfold r at h
  unfold ecCharge at h h'
  linarith only [h,h']

lemma ecCharge_total (S : Finset ℕ) (U : ℕ → Finset ℕ) (k : ℕ)
    (hr : ∀ i < k, ∀ t ∈ U i, ecRich S t (t+2^d*2^i) (2^i) (M+1))
    (hs : ∀ i < k, ∀ t ∈ U i, ∀ u ∈ U i, t < u → t+2^d*2^i ≤ u) :
    M*(∑ i ∈ range k, (U i).card) ≤ 4*(d+1)*S.card := by
  have h1 := sum_le_sum (s:=range k) (fun i hi =>
    ecCharge_one (hr i (mem_range.mp hi)) (hs i (mem_range.mp hi)))
  rw [←Finset.mul_sum,←Finset.mul_sum] at h1
  have h2 := epfGapTotal_sum S k (d+1)
  have he : (M:ℝ)*(∑ i ∈ range k, ((U i).card:ℝ)) ≤ 4*((d+1:ℕ):ℝ)*S.card := by
    linarith only [h1,h2]
  exact_mod_cast he

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

structure ecParams where
  d : ℕ
  E : ℕ
  M : ℕ
  Z : ℕ
  de : d ≤ E
  sum : 4*(d+1)*Z ≤ M

variable {G : ecParams}

def ecRoom (S : Finset ℕ) (t w : ℕ) : Prop :=
  ∀ y ∈ S, y < t → y+w ≤ t

lemma ecRoom_mono (h : ecRoom S t w) (h' : u ≤ w) :
    ecRoom S t u := fun y hy hy' => (Nat.add_le_add_left h' y).trans (h _ hy hy')

def ecAnn (S : Finset ℕ) (t i : ℕ) : Prop :=
  ∃ y ∈ S, t+2^i ≤ y ∧ y < t+2*2^i

def ecPaid (S : Finset ℕ) (t i : ℕ) : Prop := ecRoom S t (2^i) ∧ ecAnn S t i

def ecBig (G : ecParams) (S : Finset ℕ) (t i : ℕ) : Prop :=
  ecRoom S t (2^(i+G.E)) ∧ ecRich S t (t+2^G.d*2^i) (2^i) (G.M+1)

noncomputable def ecLevel (G : ecParams) (S : Finset ℕ) (t n : ℕ) :=
  ((range n).filter (ecPaid S t)).card +
    G.Z * ((range (n-G.E)).filter (ecBig G S t)).card

lemma ecLevel_mono (G : ecParams) (S : Finset ℕ) (t : ℕ) : Monotone (ecLevel G S t) := by
  intro i j h
  exact Nat.add_le_add (card_le_card (filter_subset_filter _ (range_mono h)))
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (range_mono (Nat.sub_le_sub_right h _)))))

lemma ecPaid_count (S : Finset ℕ) (n : ℕ) :
    ∑ t ∈ S, ((range n).filter (ecPaid S t)).card ≤ 32*S.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter]
  apply epf_paid_scales
  · intro i _ t ht
    obtain ⟨ht,h1,h2⟩ := mem_filter.mp ht
    exact ⟨ht,h2⟩
  intro i _ t ht u hu htu
  exact (mem_filter.mp hu).2.1 _ (mem_filter.mp ht).1 htu

lemma ecBig_count (G : ecParams) (S : Finset ℕ) (n : ℕ) :
    G.M * (∑ t ∈ S, ((range n).filter (ecBig G S t)).card) ≤
      4*(G.d+1)*S.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter]
  apply ecCharge_total
  · intro i _ t ht
    exact (mem_filter.mp ht).2.2
  intro i _ t ht u hu htu
  apply (ecRoom_mono (mem_filter.mp hu).2.1 _ _ (mem_filter.mp ht).1 htu)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := G.de; omega)

lemma ecLevel_total (G : ecParams) (S : Finset ℕ) (n : ℕ) :
    ∑ t ∈ S, ecLevel G S t n ≤ 33*S.card := by
  unfold ecLevel
  rw [sum_add_distrib,←mul_sum]
  have h1 := ecBig_count G S (n-G.E)
  have h2 := (Nat.mul_le_mul_right _ G.sum).trans h1
  rw [mul_assoc] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  linarith only [h3,ecPaid_count S n]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

lemma ecAnn_between (hs : ¬∃ j, l ≤ j ∧ j < n ∧ ecAnn S t j) :
    ∀ y ∈ S, t+2^l ≤ y → t+2^n ≤ y := by
  intro y hy hy'
  have hu : 0 < y-t := lt_of_lt_of_le (Nat.two_pow_pos l) (by omega)
  by_contra hh
  have hm := Nat.log_lt_of_lt_pow hu.ne' (show y-t < 2^n by omega)
  have hc := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^l ≤ y-t by omega)
  refine hs ⟨_,hc,hm,y,hy,?_,?_⟩
  · have := Nat.pow_log_le_self 2 hu.ne'
    omega
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (y-t)
  rw [pow_succ'] at this
  omega

def ecFallback (a b C K : ℕ) : Prop :=
  ∀ t u v l n : ℕ, ∀ S T : Finset ℕ,
    2^(l+evCost K n) ≤ u-t → u-t ≤ 2^(l+n) → u+2^(l+evCost K n) ≤ v →
    ecBurst a b C t v S → ecBurst a b C u v T →
    ∃ j, l ≤ j ∧ j < l+evCost K n ∧ (ecAnn S t j ∨ ecAnn T u j)

lemma ecFallback_exists (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) (C : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ecFallback a b C K := by
  obtain ⟨E,hE,hf⟩ := epfPair_fallback_nat ha hb hi
  let D := 2*a+2*b
  have hD : D ≤ 2^D := (Nat.lt_two_pow_self (n := D)).le
  have ha' : 2*a ≤ 2^D := le_trans (Nat.le_add_right _ _) hD
  have hb' : 2*b ≤ 2^D := le_trans (Nat.le_add_left _ _) hD
  let K := E*(D+1)+(C+2)
  have hK : 1 ≤ K := by unfold K; omega
  refine ⟨K,hK,?_⟩
  intro t u v l n S T h1 h2 h3 hS hT
  let w := 2^l
  let k := E*(w+D)*(n+2)^3
  let R := 2^(l+evCost K n)
  have hw : 1 ≤ w := Nat.two_pow_pos _
  have hw' : w ≤ R := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hk : k+2+C ≤ R := by
    have hu := evCost_width (n := n) hK hw
    have hd : w+D ≤ (D+1)*w := by nlinarith
    have h4 := Nat.mul_le_mul_right ((n+2)^3) (Nat.mul_le_mul_left E hd)
    have h5 := Nat.mul_le_mul_left (C+2) (show 0 < w*(n+2)^3 by positivity)
    unfold R k
    rw [pow_add]
    change E*(w+D)*(n+2)^3+2+C ≤ w*2^(evCost K n)
    unfold K at hu ⊢
    linarith only [hu,h4,h5,Nat.zero_le w]
  have htu : t ≤ u := by have := Nat.two_pow_pos (l+evCost K n); omega
  have h4 : u+w-(t+w) = u-t := by omega
  have h5 : E*(w+D) ≤ u+w-(t+w) := by
    have := Nat.mul_le_mul_left (E*(w+D)) (show 0 < (n+2)^3 by positivity)
    have hh : k ≤ R := by omega
    rw [h4]
    exact (by simpa using this : E*(w+D) ≤ k).trans (hh.trans h1)
  have h6 : u+w-(t+w) ≤ (w+D)*2^(n+2) := by
    rw [h4]
    apply h2.trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra hr
  apply hf (t+w) (u+w) (w+D) (n+2) k (by omega) (by omega) h5 h6 le_rfl
  · refine ecWitness ha hb ha' hb' hS hw' (by dsimp only [R]; omega)
      (ecAnn_between ?_) hk
    rintro ⟨j,hj,hj',hh⟩
    exact hr ⟨j,hj,hj',Or.inl hh⟩
  refine ecWitness ha hb ha' hb' hT hw' h3 (ecAnn_between ?_) hk
  rintro ⟨j,hj,hj',hh⟩
  exact hr ⟨j,hj,hj',Or.inr hh⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

def ecWidth (W J i : ℕ) := 2^(W+i*J)-1

lemma ecWidth_lt (W J i : ℕ) : ecWidth W J i < 2^(W+i*J) :=
  Nat.sub_lt (Nat.two_pow_pos _) (by decide)

lemma ecWidth_lt_iff : ecWidth W J i < n ↔ 2^(W+i*J) ≤ n := by
  have := Nat.two_pow_pos (W+i*J)
  unfold ecWidth
  omega

lemma ecWidth_le_iff : n ≤ ecWidth W J i ↔ n < 2^(W+i*J) :=
  by rw [←not_lt,ecWidth_lt_iff,not_le]

def ecGrowth (S : Finset ℕ) (g : ℕ → ℕ → ℕ) (W J C : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ i k : ℕ, i ≤ k →
    ecWidth W J k < b-a → b-a ≤ ecWidth W J (k+1) →
    (k-i)*J ≤ evCost C ((k-i+1)*J) *
    ((g a (k+1) - g a i) + (g b (k+1) - g b i) + 1)

noncomputable def ecLast (g : ℕ → ℕ → ℕ) (E a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
      let i := ecLast g E a k
      if evThreshold E (k+1-i) ≤ g a (k+2) - g a i then k+1 else i

lemma ecLast_le (g : ℕ → ℕ → ℕ) (E a k : ℕ) : ecLast g E a k ≤ k := by
  induction k with
  | zero => simp [ecLast]
  | succ k ih =>
    rw [ecLast]
    split <;> omega

lemma ecLast_marked (he : ecLast g E a k = i) (hf : ecLast g E a (k+1) = k+1) :
    evThreshold E (k+1-i) ≤ g a (k+2)-g a i := by
  have hh := ecLast_le g E a k
  rw [ecLast,he] at hf
  split at hf <;> omega

lemma ecLast_skipped (he : ecLast g E a (k+1) = i) (hi : i < k+1) :
    ecLast g E a k = i ∧
    g a (k+2)-g a i < evThreshold E (k+1-i) := by
  rw [ecLast] at he
  split at he
  · omega
  next h =>
    rw [←he]
    exact ⟨rfl,lt_of_not_ge h⟩

lemma ecLast_back (he : ecLast g E a k = i) : ecLast g E a i = i := by
  induction k with
  | zero =>
    rw [ecLast] at he
    rw [←he,ecLast]
  | succ k ih =>
    have hh := ecLast_le g E a (k+1)
    by_cases h : i < k+1
    · exact ih (ecLast_skipped he h).1
    rw [show i = k+1 by omega]
    omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

lemma ecLast_close (he : ecGrowth S g W J C)  (hJ : evLong C E J)
    (ha₀ : a ∈ S) (hb₀ : b ∈ S) (ha : ecLast g E a k = i) (hb : ecLast g E b k = i)
    (hu : b-a ≤ ecWidth W J (k+1)) : b-a ≤ ecWidth W J (i+1) := by
  induction k with
  | zero =>
    rw [ecLast] at ha
    rwa [←ha]
  | succ k ih =>
    have hh := ecLast_le g E a (k+1)
    by_cases h : i = k+1
    · rwa [h]
    have hi : i < k+1 := by omega
    obtain ⟨ha',ha''⟩ := ecLast_skipped ha hi
    obtain ⟨hb',hb''⟩ := ecLast_skipped hb hi
    apply ih ha' hb'
    by_contra! h'
    have h₀ := he _ ha₀ _ hb₀ _ _ hi.le h' hu
    rw [show k+1+1=k+2 by omega] at h₀
    have h₁ := hJ (k+1-i) (by omega)
    exact h₁.not_ge (h₀.trans (Nat.mul_le_mul_left _ (by omega)))

lemma ecLast_shrink (he : ecGrowth S g W J C)  (hJ : evLong C E J)
    (ht : T ⊆ S) (hd : epvWindow (ecWidth W J (k+1)) T)
    (hh : ∀ a ∈ T, ecLast g E a k = i) :
    epvWindow (ecWidth W J (i+1)) T :=
  fun _ ha _ hb => ecLast_close he hJ (ht ha) (ht hb) (hh _ ha) (hh _ hb) (hd _ ha _ hb)

noncomputable def ecWeight (g : ℕ → ℕ → ℕ) (s δ : ℝ) (i a : ℕ) :=
  s^(g a (i+1))*δ^(g a (i+1)+g a i)

lemma ecWeight_pos (hs : 0 < s) (hδ : 0 < δ) (g : ℕ → ℕ → ℕ) (i a : ℕ) :
    0 < ecWeight g s δ i a := by
  unfold ecWeight
  positivity

lemma ecWeight_mono (hm : ∀ a, Monotone (g a)) (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hi : i ≤ k) :
    (s*δ^2)^(g a (k+1)) ≤ ecWeight g s δ i a := by
  rw [ecWeight,mul_pow,←pow_mul]
  have h₀ := hm a (Nat.add_le_add_right hi 1)
  have h₁ := hm a (show i ≤ i+1 by omega)
  exact mul_le_mul (pow_le_pow_of_le_one hs.le hs' h₀)
    (pow_le_pow_of_le_one hδ.le hδ' (by omega)) (by positivity) (by positivity)

lemma ecWeight_transfer (hm : ∀ a, Monotone (g a)) (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ecLast g E a k = i) (hf : ecLast g E a (k+1) = k+1) :
    ecWeight g s δ (k+1) a ≤ δ^(evThreshold E (k+1-i))*
    (s^(g a (k+2)-g a (k+1))*ecWeight g s δ i a) := by
  have hi := ecLast_le g E a k
  rw [he] at hi
  exact evWeight_aux hs hs' hδ hδ' (hm _ (Nat.le_succ i))
    (hm _ (Nat.add_le_add_right hi 1))
    (hm _ (Nat.le_succ (k+1))) (ecLast_marked he hf)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L J h r p q n m t u v w i j k : ℕ} {B S T : Finset ℕ}
  {X : ℕ → ℝ} {M A ρ s θ δ : ℝ} {U : ℕ → ℕ} {g : ℕ → ℕ → ℕ}

lemma ecWindow_card (hd : epvWindow w S) : S.card ≤ w+1 := by
  apply evSeparated_count (show 1 ≤ 2 by decide) (fun _ _ _ _ h => by omega)
  intro a ha b hb
  have := hd a ha b hb
  omega

lemma ecWeight_initial (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : epvWindow w S) :
    ∑ a ∈ S, ecWeight g s δ 0 a ≤ (w:ℝ)+1 := by
  have hh (a) (_ : a ∈ S) : ecWeight g s δ 0 a ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hs.le hs') (by positivity) (pow_le_one₀ hδ.le hδ')
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ecWindow_card hd

def ecBlockBranch (S : Finset ℕ) (g : ℕ → ℕ → ℕ) (s A : ℝ) (W J : ℕ) : Prop :=
  ∀ k : ℕ, ∀ T : Finset ℕ, T ⊆ S → epvWindow (ecWidth W J (k+1)) T →
    ∀ X : ℕ → ℝ, (∀ a ∈ T, 0 ≤ X a) → ∀ M : ℝ, evShare (ecWidth W J k) T X M →
    ∑ a ∈ T, s^(g a (k+1) - g a k)*X a ≤ A*M

def ecCeiling (g : ℕ → ℕ → ℕ) (S : Finset ℕ) (W J E : ℕ) (s δ : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, ∀ T : Finset ℕ, T ⊆ S → epvWindow (ecWidth W J (i+1)) T →
    (∀ a ∈ T, ecLast g E a i = i) → ∑ a ∈ T, ecWeight g s δ i a ≤ F i

lemma ecCeiling.share {F : ℕ → ℝ} (hc : ecCeiling g S W J E s δ F)
    (he : ecGrowth S g W J C) (hm : ∀ a, Monotone (g a)) (hJ : evLong C E J)
    (ht : T ⊆ S) (hh : ∀ a ∈ T, ecLast g E a k = i) :
    evShare (ecWidth W J (k+1)) T (ecWeight g s δ i) (F i) := by
  intro V hv hd
  exact hc i V (hv.trans ht) (ecLast_shrink he hJ (hv.trans ht) hd (fun a ha => hh a (hv ha)))
    (fun a ha => ecLast_back (hh a (hv ha)))

lemma ecCeiling.step {F : ℕ → ℝ} (hc : ecCeiling g S W J E s δ F)
    (he : ecGrowth S g W J C) (hm : ∀ a, Monotone (g a)) (hJ : evLong C E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : ecBlockBranch S g s A W J) (ht : T ⊆ S) (hd : epvWindow (ecWidth W J (k+2)) T)
    (hh : ∀ a ∈ T, ecLast g E a (k+1) = k+1) :
    ∑ a ∈ T, ecWeight g s δ (k+1) a ≤
      ∑ i ∈ range (k+1), evToll A δ E (k+1-i)*F i := by
  let f (a) := ecLast g E a k
  have hf (a) (_ : a ∈ T) : f a ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ecLast_le _ _ _ _))
  rw [←sum_fiberwise_of_maps_to hf]
  apply Finset.sum_le_sum
  intro i _
  let V := T.filter (fun a => f a = i)
  have hv : V ⊆ T := filter_subset _ _
  have hx (a) (ha : a ∈ V) : f a = i := (mem_filter.mp ha).2
  have hy := hb (k+1) V (hv.trans ht) (hd.subset hv) _ (fun a _ => (ecWeight_pos hs hδ g i a).le)
    _ (hc.share he hm hJ (hv.trans ht) hx)
  rw [evToll,mul_comm A,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (by positivity))
  rw [mul_sum]
  exact sum_le_sum fun a ha => ecWeight_transfer hm hs hs' hδ hδ' (hx a ha) (hh a (hv ha))

lemma ecCeiling.finish {F : ℕ → ℝ} (hc : ecCeiling g S W J E s δ F)
    (he : ecGrowth S g W J C) (hm : ∀ a, Monotone (g a)) (hJ : evLong C E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hd : epvWindow (ecWidth W J (k+1)) S) :
    ∑ a ∈ S, (s*δ^2)^(g a (k+1)) ≤ ∑ i ∈ range (k+1), F i := by
  let f (a) := ecLast g E a k
  have hf (a) (_ : a ∈ S) : f a ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (ecLast_le _ _ _ _))
  rw [←sum_fiberwise_of_maps_to hf]
  apply Finset.sum_le_sum
  intro i hi
  let V := S.filter (fun a => f a = i)
  have hv : V ⊆ S := filter_subset _ _
  have hx (a) (ha : a ∈ V) : f a = i := (mem_filter.mp ha).2
  have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  apply (Finset.sum_le_sum (s:=V) (fun _ _ => ecWeight_mono hm hs hs' hδ hδ' hi')).trans
  exact hc.share he hm hJ hv hx V Subset.rfl (hd.subset hv)

lemma ecMarked_total (he : ecGrowth S g W J C) (hm : ∀ a, Monotone (g a)) (hJ : evLong C E J)
    (hs : 0 < s) (hs' : s ≤ 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hb : ecBlockBranch S g s A W J) (ht : ∀ l, ∑ i ∈ range l, evToll A δ E (i+1) ≤ 1/2)
    (hd : epvWindow (ecWidth W J (k+1)) S) :
    ∑ a ∈ S, (s*δ^2)^(g a (k+1)) ≤ 2*((ecWidth W J 1:ℝ)+1) := by
  choose T hT using fun i => evMaximal_mass S (fun a => ecLast g E a i = i)
    (ecWidth W J (i+1)) (ecWeight g s δ i)
  let F (i) := ∑ a ∈ T i, ecWeight g s δ i a
  have hc : ecCeiling g S W J E s δ F := fun i => (hT i).2.2.2
  have hf (i) : 0 ≤ F i := sum_nonneg fun a _ => (ecWeight_pos hs hδ g i a).le
  have h₀ : F 0 ≤ (ecWidth W J 1:ℝ)+1 := ecWeight_initial hs hs' hδ hδ' (hT 0).2.1
  have h₁ (i) : F (i+1) ≤ ∑ j ∈ range (i+1), evToll A δ E (i+1-j)*F j :=
    hc.step he hm hJ hs hs' hδ hδ' hb (hT (i+1)).1 (hT (i+1)).2.1 (hT (i+1)).2.2.1
  apply (hc.finish he hm hJ hs hs' hδ hδ' hd).trans
  apply (evTriangle_sum F _ _ hf ht h₁).trans
  linarith only [h₀]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

lemma ecCount_lt {P : ℕ → Prop} [DecidablePred P]
    (hp : P i) (hl : n ≤ i) (hu : i < m) :
    ((range n).filter P).card < ((range m).filter P).card := by
  apply card_lt_card
  refine ⟨filter_subset_filter _ (range_mono (by omega)),?_⟩
  intro h
  have := mem_range.mp (mem_filter.mp (h (mem_filter.mpr ⟨mem_range.mpr hu,hp⟩))).1
  omega

lemma ecLevel_paid (G : ecParams) (hp : ecPaid S t i) (hl : n ≤ i) (hu : i < m) :
    ecLevel G S t n < ecLevel G S t m :=
  Nat.add_lt_add_of_lt_of_le (ecCount_lt hp hl hu)
    (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (range_mono (Nat.sub_le_sub_right (by omega) _)))))

lemma ecLevel_big (hp : ecBig G S t i) (hl : n ≤ i+G.E) (hu : i+G.E < m) :
    ecLevel G S t n + G.Z ≤ ecLevel G S t m := by
  have hh := ecCount_lt hp (show n-G.E ≤ i by omega) (show i < m-G.E by omega)
  rw [ecLevel,ecLevel,add_assoc]
  apply Nat.add_le_add (card_le_card (filter_subset_filter _ (range_mono (by omega))))
  rw [←Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hh

structure ecBand (a b C : ℕ) (S : Finset ℕ) (f : ℕ → Finset ℕ) (v q : ℕ) : Prop where
  room : ∀ t ∈ S, ecRoom (f t) t (2^q)
  right : ∀ t ∈ S, t+2^q ≤ v
  small : ∀ t ∈ S, ∀ u ∈ S, u-t < 2^q
  burst : ∀ t ∈ S, ecBurst a b C t v (f t)

lemma ecLevel_pair (hf : ecFallback a b C K) (hp : ecBand a b C S f v q)
    (G : ecParams) (ht : t ∈ S) (hu : u ∈ S)
    (hl : 2^(l+j) ≤ u-t) (hh : u-t ≤ 2^(l+n)) :
    j ≤ evCost K n * ((ecLevel G (f t) t (l+j) - ecLevel G (f t) t l) +
      (ecLevel G (f u) u (l+j) - ecLevel G (f u) u l) + 1) := by
  let g (i : ℕ) := ecLevel G (f t) t (l+i) + ecLevel G (f u) u (l+i)
  have hm : Monotone g := fun _ _ h => Nat.add_le_add
    (ecLevel_mono _ _ _ (Nat.add_le_add_left h _))
    (ecLevel_mono _ _ _ (Nat.add_le_add_left h _))
  have hi (i : ℕ) (h : i+evCost K n ≤ j) : g i < g (i+evCost K n) := by
    have h1 : 2^(l+i+evCost K n) ≤ u-t :=
      le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hl
    have h2 := h1.trans (hp.small _ ht _ hu).le
    have h3 := hp.right _ hu
    have h4 : u-t ≤ 2^(l+i+n) := hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨r,h5,h6,h7⟩ := hf t u v _ _ _ _ h1 h4 (by omega) (hp.burst _ ht) (hp.burst _ hu)
    have h8 : 2^r ≤ 2^q := le_trans (Nat.pow_le_pow_right (by decide) h6.le) h2
    rcases h7 with h7|h7
    · exact Nat.add_lt_add_of_lt_of_le
        (ecLevel_paid _ ⟨ecRoom_mono (hp.room _ ht) h8,h7⟩ h5 (by omega))
        (ecLevel_mono _ _ _ (by omega))
    exact Nat.add_lt_add_of_le_of_lt (ecLevel_mono _ _ _ (by omega))
      (ecLevel_paid _ ⟨ecRoom_mono (hp.room _ hu) h8,h7⟩ h5 (by omega))
  apply (evRate g hm (evCost_pos _ _) hi).trans
  apply Nat.mul_le_mul_left
  dsimp only [g,Nat.add_zero]
  omega

noncomputable def ecGrade (G : ecParams) (f : ℕ → Finset ℕ) (W J t i : ℕ) :=
  ecLevel G (f t) t (W+i*J)

lemma ecGrade_mono (G : ecParams) (f : ℕ → Finset ℕ) (W J t : ℕ) :
    Monotone (ecGrade G f W J t) :=
  fun _ _ h => ecLevel_mono _ _ _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

lemma ecGrade_growth (hf : ecFallback a b C K) (hp : ecBand a b C S f v q)
    (G : ecParams) (W J : ℕ) : ecGrowth S (ecGrade G f W J) W J K := by
  intro t ht u hu i k hi hl hh
  have h1 : W+k*J = W+i*J+(k-i)*J := by
    rw [add_assoc,←add_mul,Nat.add_sub_of_le hi]
  have h2 : W+(k+1)*J = W+i*J+(k-i+1)*J := by
    rw [add_assoc,←add_mul,←add_assoc,Nat.add_sub_of_le hi]
  have h3 := ecWidth_lt_iff.mp hl
  have h4 := (ecWidth_le_iff.mp hh).le
  rw [h1] at h3
  rw [h2] at h4
  have h5 := ecLevel_pair hf hp G ht hu h3 h4
  rw [←h1] at h5
  apply h5.trans
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.add_le_add (Nat.sub_le_sub_right (ecGrade_mono G f W J t (Nat.le_succ k)) _)
    (Nat.sub_le_sub_right (ecGrade_mono G f W J u (Nat.le_succ k)) _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

lemma ecParams_choice (Z : ℕ) :
    ∃ d M : ℕ, 4*(d+1)*Z ≤ M ∧ 8*((M+1)*(M+1))+3 ≤ 2^d := by
  let m := 16*(8*Z)+1
  refine ⟨2*m+6,2^m,?_,?_⟩
  · have := evLog_large (m := m) (D := 8*Z) rfl
    linarith
  rw [pow_add 2 (2*m) 6,two_mul m,pow_add 2 m m]
  norm_num
  have := Nat.two_pow_pos m
  nlinarith

def ecDispute (a b C W : ℕ) (G : ecParams) : Prop :=
  ∀ j ≥ W, ∀ t u v : ℕ, ∀ S T : Finset ℕ,
    2^j ≤ u-t → u-t ≤ 2^(j+1) → u+2^j ≤ v →
    ecBurst a b C t v S → ecBurst a b C u v T →
    ecRich S t (t+2^G.d*2^(j-G.E)) (2^(j-G.E)) (G.M+1) ∨
    ecRich T u (u+2^G.d*2^(j-G.E)) (2^(j-G.E)) (G.M+1)

lemma ecDispute_exists (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j)
    (C Z : ℕ) : ∃ G : ecParams, ∃ W : ℕ, 1 ≤ W ∧ G.E ≤ W ∧ G.Z = Z ∧
      ecDispute a b C W G := by
  obtain ⟨d,M,hm,hd⟩ := ecParams_choice Z
  obtain ⟨E,W,he,hw,hf⟩ := ecRich_dispute ha hb hi C (M+1) d hd
  refine ⟨⟨d,E,M,Z,he,hm⟩,W+1,by omega,hw.trans (Nat.le_succ W),rfl,?_⟩
  exact fun j hj => hf j (by omega)

lemma ecGrade_big (hp : ecBand a b C S f v q) (ht : t ∈ S)
    (hE : G.E ≤ W) (hl : W+k*J ≤ j) (hh : j < W+(k+1)*J)
    (hr : 2^j ≤ 2^q)
    (hc : ecRich (f t) t (t+2^G.d*2^(j-G.E)) (2^(j-G.E)) (G.M+1)) :
    G.Z ≤ ecGrade G f W J t (k+1) - ecGrade G f W J t k := by
  have h1 : j-G.E+G.E=j := by omega
  have h2 : ecBig G (f t) t (j-G.E) := ⟨ecRoom_mono (hp.room _ ht) (by rwa [h1]),hc⟩
  have h3 := ecLevel_big h2 (n := W+k*J) (m := W+(k+1)*J) (by omega) (by omega)
  unfold ecGrade
  omega

lemma ecGrade_close (hp : ecBand a b C S f v q) (ht : t ∈ S) (hu : u ∈ S)
    (hE : G.E ≤ W) (hd : ecDispute a b C W G)
    (ht' : ecGrade G f W J t (k+1) - ecGrade G f W J t k < G.Z)
    (hu' : ecGrade G f W J u (k+1) - ecGrade G f W J u k < G.Z)
    (h : u-t ≤ ecWidth W J (k+1)) : u-t ≤ ecWidth W J k := by
  by_contra! h'
  have hl := ecWidth_lt_iff.mp h'
  have hh := ecWidth_le_iff.mp h
  have htu := lt_of_lt_of_le (Nat.two_pow_pos _) hl
  let j := Nat.log 2 (u-t)
  have hl' : W+k*J ≤ j := Nat.le_log_of_pow_le (by decide) hl
  have hh' : j < W+(k+1)*J := Nat.log_lt_of_lt_pow htu.ne' hh
  have h1 : 2^j ≤ u-t := Nat.pow_log_le_self _ htu.ne'
  have h2 : u-t ≤ 2^(j+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have h3 := h1.trans (hp.small _ ht _ hu).le
  rcases hd j (by omega) t u v _ _ h1 h2
      ((Nat.add_le_add_left h3 _).trans (hp.right _ hu)) (hp.burst _ ht) (hp.burst _ hu)
      with h4|h4
  · exact ht'.not_ge (ecGrade_big hp ht hE hl' hh' h3 h4)
  exact hu'.not_ge (ecGrade_big hp hu hE hl' hh' h3 h4)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

lemma ecWidth_succ_bound (hw : 1 ≤ W) (J k : ℕ) :
    1 ≤ ecWidth W J k ∧ ecWidth W J k ≤ ecWidth W J (k+1) ∧
    ecWidth W J (k+1) ≤ 2^J*2*ecWidth W J k := by
  have hh : 2 ≤ 2^(W+k*J) := le_trans
    (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  unfold ecWidth
  have hl := Nat.two_pow_pos J
  have hu : W+(k+1)*J = J+(W+k*J) := by ring
  rw [hu,pow_add _ J]
  refine ⟨by omega,Nat.sub_le_sub_right (by nlinarith) _,?_⟩
  apply (Nat.sub_le _ _).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

lemma ecShare_bound {X : ℕ → ℝ} {M : ℝ} (hw : 1 ≤ W)
    (hx : evShare (ecWidth W J k) U X M) (hd : epvWindow (ecWidth W J (k+1)) U) :
    ∑ t ∈ U, X t ≤ 6*(2:ℝ)^J*M := by
  obtain ⟨h1,h2,h3⟩ := ecWidth_succ_bound hw J k
  apply (hx.scale h1 h2 U Subset.rfl hd).trans
  apply mul_le_mul_of_nonneg_right _ hx.nonneg
  apply (div_le_iff₀ (show (0:ℝ) < ecWidth W J k by positivity)).mpr
  have h4 : (ecWidth W J (k+1):ℝ) ≤ 2^J*2*ecWidth W J k := by exact_mod_cast h3
  linarith

lemma ecBranch_aux {X : ℕ → ℝ} {M : ℝ} (hw : 1 ≤ W) (hs : 0 < δ) (hs' : δ ≤ 1)
    (hz : δ^G.Z*(6*2^J) ≤ 1)
    (P : ℕ → ℕ) (hd : epvWindow (ecWidth W J (k+1)) U)
    (hl : epvWindow (ecWidth W J k) (U.filter (fun t => P t < G.Z)))
    (hx : ∀ t ∈ U, 0 ≤ X t) (hm : evShare (ecWidth W J k) U X M) :
    ∑ t ∈ U, δ^(P t)*X t ≤ 2*M := by
  let Q t := P t < G.Z
  rw [←sum_filter_add_sum_filter_not U Q,two_mul]
  apply add_le_add
  · apply le_trans _ (hm _ (filter_subset Q _) hl)
    exact sum_le_sum fun t ht => mul_le_of_le_one_left
      (hx _ (mem_filter.mp ht).1) (pow_le_one₀ hs.le hs')
  let V := U.filter (fun t => ¬Q t)
  have hv : V ⊆ U := filter_subset _ _
  have h1 := mul_le_mul_of_nonneg_left (ecShare_bound hw (hm.subset hv) (hd.subset hv))
    (show 0 ≤ δ^G.Z by positivity)
  have h2 := mul_le_mul_of_nonneg_right hz hm.nonneg
  rw [mul_assoc,one_mul] at h2
  apply le_trans _ (h1.trans h2)
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.le hs'
    (le_of_not_gt (mem_filter.mp ht).2)) (hx t (hv ht))

lemma ecBranch (hp : ecBand a b C S f v q) (hE : G.E ≤ W) (hd : ecDispute a b C W G)
    (hw : 1 ≤ W) (hs : 0 < δ) (hs' : δ ≤ 1) (hz : δ^G.Z*(6*2^J) ≤ 1) :
    ecBlockBranch S (ecGrade G f W J) δ 2 W J := by
  intro k U hu h1 X hx M hm
  refine ecBranch_aux hw hs hs' hz _ h1 ?_ hx hm
  intro t ht u hu'
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  obtain ⟨hu',hu''⟩ := mem_filter.mp hu'
  exact ecGrade_close hp (hu ht) (hu hu') hE hd ht' hu'' (h1 _ ht _ hu')

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

def ecBandBound (a b C : ℕ) (G : ecParams) (δ A : ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ T v q : ℕ, v ≤ T → ∀ S : Finset ℕ, ∀ f : ℕ → Finset ℕ, ecBand a b C S f v q →
    ∑ t ∈ S, δ^(3*ecLevel G (f t) t (N T)) ≤ A

lemma ecBandBound_exists (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j)
    (C : ℕ) (hs : 0 < δ) (hs' : δ < 1) :
    ∃ G : ecParams, ∃ A : ℝ, ∃ N : ℕ → ℕ, 1 ≤ A ∧ (∀ t, t ≤ N t) ∧
      ecBandBound a b C G δ A N := by
  obtain ⟨K,_,hf⟩ := ecFallback_exists ha hb hi C
  obtain ⟨E,he⟩ := evToll_exists (by norm_num : (1:ℝ) ≤ 2) hs hs'
  obtain ⟨J,hJ,hj⟩ := evLong_exists K E
  obtain ⟨Z,hz⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1/(6*2^J) by positivity) hs'
  obtain ⟨G,W,hw,hE,hZ,hd⟩ := ecDispute_exists ha hb hi C Z
  have hz' : δ^G.Z*(6*2^J) ≤ 1 := by
    rw [hZ]
    exact ((lt_div_iff₀ (by positivity)).mp hz).le
  let N (T : ℕ) := W+(T+1)*J
  have hN (T : ℕ) : T ≤ N T := by
    unfold N
    nlinarith
  refine ⟨G,2*((ecWidth W J 1:ℝ)+1),N,by linarith [Nat.cast_nonneg (α:=ℝ) (ecWidth W J 1)],hN,?_⟩
  intro T v q hv S f hp
  have hw' : epvWindow (ecWidth W J (T+1)) S := by
    intro t ht u hu
    apply ecWidth_le_iff.mpr
    have := hp.right _ hu
    exact lt_of_le_of_lt ((Nat.sub_le u t).trans ((Nat.le_add_right _ _).trans (this.trans hv)))
      ((hN T).trans_lt Nat.lt_two_pow_self)
  have hh := ecMarked_total (ecGrade_growth hf hp G W J) (ecGrade_mono G f W J) hj
    hs hs'.le hs hs'.le (ecBranch hp hE hd hw hs hs'.le hz') he hw'
  rw [show δ*δ^2 = δ^3 by ring] at hh
  simp only [←pow_mul,ecGrade] at hh
  exact hh

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

def ecInit (B : Finset ℕ) (u : ℕ) (x y : ℝ) : Prop :=
  ∀ b ∈ B, epfRound (epfQ b u*x) = epfRound (epfQ b u*y)

def ecLink (B : Finset ℕ) (u t : ℕ) (x y : ℝ) : Prop :=
  ecInit B u x y ∧
  ∀ b ∈ B, ∀ i, u ≤ epfTime b i → epfTime b i < t → epfDigit b i x = epfDigit b i y

lemma ecLink.refl (B : Finset ℕ) (u t : ℕ) (x : ℝ) : ecLink B u t x x :=
  ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩

lemma ecLink.symm (h : ecLink B u t x y) : ecLink B u t y x :=
  ⟨fun b hb => (h.1 b hb).symm,fun b hb i hi hi' => (h.2 b hb i hi hi').symm⟩

lemma ecLink.trans (h : ecLink B u t x y) (h' : ecLink B u t y z) : ecLink B u t x z :=
  ⟨fun b hb => (h.1 b hb).trans (h'.1 b hb),
   fun b hb i hi hi' => (h.2 b hb i hi hi').trans (h'.2 b hb i hi hi')⟩

lemma ecLink.mono (h : ecLink B u t x y) (hw : w ≤ t) : ecLink B u w x y :=
  ⟨h.1,fun b hb i hi hi' => h.2 b hb i hi (hi'.trans_le hw)⟩

lemma ecLink.of_trace (hr : ∀ b ∈ B, 2 ≤ b) (hi : ecInit B u x y)
    (ht : epfTrace B u t x = epfTrace B u t y) : ecLink B u t x y :=
  ⟨hi,fun b hb => epfTrace_digit (hr _ hb) hb ht⟩

lemma ecLink.fire (h : ecLink B u t x y) (hu : u ≤ w) (ht : w < t)
    (hf : epfFires B x w) : epfFires B y w := by
  obtain ⟨b,hb,i,hi,hi'⟩ := hf
  exact ⟨b,hb,i,hi,(h.2 b hb i (by omega) (by omega)) ▸ hi'⟩

lemma ecLink.event (h : ecLink B u t x y) (ht : w < t)
    (hf : w ∈ epfSupport B u v x) : w ∈ epfSupport B u v y := by
  obtain ⟨hw,hf⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hw,h.fire (mem_Ico.mp hw).1 ht hf⟩

lemma ecLink.round (hb : 2 ≤ b) (hB : b ∈ B) (h : ecLink B u t x y)
    (hu : u ≤ t) : ecRound b t x y = 0 := by
  rw [ecRound_eq hb hu (h.2 b hB),ecRound,h.1 b hB,sub_self,mul_zero]

lemma ecLink.upper (hb : 2 ≤ b) (hB : b ∈ B) (h : ecLink B u t x y)
    (hu : u ≤ t) : (2:ℝ)^t*|x-y| ≤ 1 := by
  have hh := ecRound_sub b t x y
  rw [ecLink.round hb hB h hu,Int.cast_zero,sub_zero,abs_mul,Nat.abs_cast] at hh
  exact (mul_le_mul_of_nonneg_right (epfQ_ge_real hb _) (abs_nonneg _)).trans hh

def ecQuiet (S : Finset ℕ) (t w : ℕ) : Prop := ∀ j ∈ S, t ≤ j → w ≤ j

lemma ecQuiet.mono (hs : ecQuiet S t w) (ht : t ≤ i) (hw : j ≤ w) :
    ecQuiet S i j := fun y hy hy' => hw.trans (hs y hy (ht.trans hy'))

lemma ecQuiet.of_digit (h : ecQuiet (epfSupport B u v x) t w) (hB : b ∈ B)
    (hu : u ≤ t) (hw : w ≤ v) (i : ℕ) (hi : t ≤ epfTime b i) (hi' : epfTime b i < w) :
    epfDigit b i x = 0 := by
  by_contra hf
  apply hi'.not_ge
  exact h _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hu.trans hi,hi'.trans_le hw⟩,b,hB,i,rfl,hf⟩) hi

lemma ecQuiet.link (h : ecLink B u A x y) (hu : u ≤ A) (hv : t ≤ v)
    (hx : ecQuiet (epfSupport B u v x) A t) (hy : ecQuiet (epfSupport B u v y) A t) :
    ecLink B u t x y := by
  refine ⟨h.1,?_⟩
  intro b hb i hi hi'
  rcases lt_or_ge (epfTime b i) A with ha|ha
  · exact h.2 b hb i hi ha
  rw [hx.of_digit hb hu hv i ha hi',hy.of_digit hb hu hv i ha hi']

lemma ecQuiet.rem (hb : 2 ≤ b) (hB : b ∈ B) (h : ecQuiet (epfSupport B u v x) t w)
    (hu : u ≤ t) (hw : w ≤ v) (ht : t ≤ w) :
    (2:ℝ)^w*|epfRem b t x| ≤ epfQ b t := by
  have he (i : ℕ) : epfDigit b i 0 = 0 := by norm_num [epfDigit,epfRound]
  have h0 : epfRem b t 0 = 0 := by norm_num [epfRem,epfRound]
  have hh := epfRem_close (x := x) (y := 0) hb ht
    (fun i hi hi' => (h.of_digit hB hu hw i hi hi').trans (he i).symm)
  rwa [h0,sub_zero] at hh

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

structure ecLaw (B : Finset ℕ) (a b C : ℕ) : Prop where
  radix : ∀ d ∈ B, 2 ≤ d
  left : a ∈ B
  right : b ∈ B
  independent : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j
  large : ∀ d ∈ B, 4*d*d ≤ 2^C
  pos : 1 ≤ C

lemma ecLaw.of_model {p : ℕ → ℕ → ℝ} (hb : epfModel B p) :
    ∃ a b C : ℕ, ecLaw B a b C := by
  have hc : 1 < B.card := by
    by_contra! h
    rcases Nat.eq_zero_or_pos B.card with h0|h1
    · have hh := hb.gcd
      simp [card_eq_zero.mp h0] at hh
    obtain ⟨b,hb'⟩ := card_eq_one.mp (show B.card = 1 by omega)
    have hh := hb.gcd
    have hu := hb.radix b (by simp [hb'])
    simp [hb'] at hh
    omega
  obtain ⟨a,ha,b,hb',hne⟩ := one_lt_card.mp hc
  let C := B.sup (fun d => 4*d*d)+1
  refine ⟨a,b,C,hb.radix,ha,hb',hb.independent _ ha _ hb' hne,?_,Nat.succ_pos _⟩
  intro d hd
  exact (le_sup (f:=fun d => 4*d*d) hd).trans
    ((Nat.le_succ _).trans Nat.lt_two_pow_self.le)

lemma ecFires_rem (b i : ℕ) (hx : epfDigit b i x ≠ 0) :
    1 ≤ 2*(b:ℝ)*|(b:ℝ)^i*x-epfRound ((b:ℝ)^i*x)| := by
  have h1 : (1:ℝ) ≤ |(epfDigit b i x : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |epfDigit b i x| by have := abs_pos.mpr hx; omega)
  have he : (epfDigit b i x:ℝ) =
      b*((b:ℝ)^i*x-epfRound ((b:ℝ)^i*x)) -
        ((b:ℝ)^(i+1)*x-epfRound ((b:ℝ)^(i+1)*x)) := by
    rw [epfDigit]
    push_cast
    ring
  rw [he] at h1
  have h2 := h1.trans (abs_sub _ _)
  rw [abs_mul,Nat.abs_cast] at h2
  linarith only [h2,epfRound_err ((b:ℝ)^(i+1)*x)]

lemma ecLink.lower (hl : ecLaw B a b C) (h : ecLink B u t x y)
    (hx : t ∈ epfSupport B u v x) (hy : ecQuiet (epfSupport B u v y) t (t+C))
    (hv : t+C ≤ v) : 1 ≤ (2:ℝ)^(t+C)*|x-y| := by
  obtain ⟨ht,d,hd,i,rfl,hi⟩ := mem_filter.mp hx
  let w := epfTime d i
  have hu : u ≤ w := (mem_Ico.mp ht).1
  have h1 : 1 ≤ 2*(d:ℝ)*|epfRem d w x| := by
    rw [epfRem,show epfQ d w=d^i from epfQ_time (hl.radix _ hd) i,Nat.cast_pow]
    exact ecFires_rem _ _ hi
  have h2 := ecQuiet.rem (hl.radix _ hd) hd hy hu hv (Nat.le_add_right _ _)
  have h3 : 1 ≤ 2*(d:ℝ)*(epfQ d w*|x-y|+|epfRem d w y|) := by
    have hh : epfRem d w x = epfQ d w*(x-y) + epfRem d w y := by
      have hh := epfRem_sub d w x y
      have hs : ecRound d w x y = 0 := ecLink.round (hl.radix _ hd) hd h hu
      unfold ecRound at hs
      rw [hs,Int.cast_zero,sub_zero] at hh
      exact sub_eq_iff_eq_add.mp hh
    rw [hh] at h1
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [abs_mul,Nat.abs_cast] using abs_add_le (epfQ d w*(x-y)) (epfRem d w y)
  have h4 : 4*(d:ℝ)*epfQ d w ≤ 2^(w+C) := by
    have hg : 4*(d:ℝ)*d ≤ 2^C := by exact_mod_cast hl.large _ hd
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_left (epfQ_lt_real (hl.radix _ hd) w).le
      (show 0 ≤ 4*(d:ℝ) by positivity),mul_le_mul_of_nonneg_left hg
        (show (0:ℝ) ≤ 2^w by positivity)]
  have h5 : 4*(d:ℝ)*|epfRem d w y| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(w+C) by positivity)
    linarith only [h4,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4*(d:ℝ) by positivity)]
  change 1 ≤ (2:ℝ)^(w+C)*|x-y|
  linarith only [h3,h5,mul_le_mul_of_nonneg_right h4 (abs_nonneg (x-y))]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

lemma ecLaw.burst (hl : ecLaw B a b C) (h : ecLink B u t x y)
    (hx : t ∈ epfSupport B u v x) (hy : ecQuiet (epfSupport B u v y) t (t+C))
    (hv : t+C ≤ v) (hw : w ≤ v)
    (hs : ∀ i ∈ epfSupport B u v x ∪ epfSupport B u v y, t ≤ i → i < w → i ∈ S) :
    ecBurst a b C t w S := by
  have ht := (mem_Ico.mp (mem_filter.mp hx).1).1
  have hh (d) (hd : d ∈ B) : ecRay d t w S x y := by
    refine ⟨ecLink.round (hl.radix _ hd) hd h ht,?_⟩
    intro i hi hi' hn
    have hu : epfTime d i ∈ Ico u v := mem_Ico.mpr ⟨ht.trans hi,hi'.trans_le hw⟩
    have h1 : epfDigit d i x = 0 := by
      by_contra hf
      exact hn (hs _ (mem_union_left _ (mem_filter.mpr ⟨hu,d,hd,i,rfl,hf⟩)) hi hi')
    have h2 : epfDigit d i y = 0 := by
      by_contra hf
      exact hn (hs _ (mem_union_right _ (mem_filter.mpr ⟨hu,d,hd,i,rfl,hf⟩)) hi hi')
    exact h1.trans h2.symm
  exact ⟨x,y,ecLink.upper (hl.radix _ hl.left) hl.left h ht,ecLink.lower hl h hx hy hv,
    hh _ hl.left,hh _ hl.right⟩

def ecPrivate (B : Finset ℕ) (u v : ℕ) (x : ℝ) (t l : ℕ) : Prop :=
  (∃ y, ecLink B u t x y ∧ ecQuiet (epfSupport B u v y) t (t+2^(2*l+2))) ∧
  ∃ w ∈ epfSupport B u v x, t+2^l ≤ w ∧ w < t+2*2^l ∧
    ∃ z, t < z ∧ z ≤ w ∧ ecQuiet (epfSupport B u v x) z w ∧
      ∀ y, ecLink B u (t+1) x y → ¬ecQuiet (epfSupport B u v y) z (t+2^(2*l+2))

lemma ecPrivate.sep (h : ecPrivate B u v x t l) (h' : ecPrivate B u v x s l) (ht : t < s) :
    t+2^l ≤ s := by
  obtain ⟨_,w,hw,h1,h2,z,hz,hz',h3,h4⟩ := h
  obtain ⟨⟨y,hy,h5⟩,_⟩ := h'
  by_contra! h
  apply h4 y (hy.mono ht)
  intro j hj hj'
  rcases le_or_gt s j with h6|h6
  · exact (Nat.add_le_add_right ht.le _).trans (h5 _ hj h6)
  have := h3 _ (hy.symm.event h6 hj) hj'
  omega

noncomputable def ecSecret (B : Finset ℕ) (u v : ℕ) (x : ℝ) (t n : ℕ) :=
  ((range n).filter (ecPrivate B u v x t)).card

lemma ecSecret_total (B : Finset ℕ) (u v n : ℕ) (x : ℝ) :
    ∑ t ∈ epfSupport B u v x, ecSecret B u v x t n ≤ 32*(epfSupport B u v x).card := by
  simp only [ecSecret,card_filter]
  rw [sum_comm]
  simp only [←card_filter]
  apply epf_paid_scales
  · intro l _ t ht
    obtain ⟨ht,_,w,hw,h1,h2,_⟩ := mem_filter.mp ht
    exact ⟨ht,w,hw,h1,h2⟩
  intro l _ t ht s hs hts
  exact ecPrivate.sep (mem_filter.mp ht).2 (mem_filter.mp hs).2 hts

lemma ecPrivate.of_must (h : ecLink B u t x y) (hy : ecQuiet (epfSupport B u v y) t
    (t+2^(2*n+2))) (hn : i ≤ n) (hn' : n ≤ 2*i+2)
    (hz : ∀ z, ecLink B u (t+1) x z → ¬ecQuiet (epfSupport B u v z) (t+2^i) (t+2^n)) :
    ∃ l, i ≤ l ∧ l < n ∧ ecPrivate B u v x t l := by
  have hx := hz x (ecLink.refl _ _ _ _)
  let S := (epfSupport B u v x).filter (fun w => t+2^i ≤ w)
  have he : ∃ w ∈ S, w < t+2^n := by
    by_contra! h'
    exact hx fun w hw hw' => h' _ (mem_filter.mpr ⟨hw,hw'⟩)
  obtain ⟨w,hw,hw'⟩ := he
  let m := S.min' ⟨w,hw⟩
  obtain ⟨hm,hm'⟩ := mem_filter.mp (S.min'_mem ⟨w,hw⟩)
  have h1 : t+2^i ≤ m := hm'
  have h2 : m ≤ w := S.min'_le _ hw
  have h3 : 0 < m-t := lt_of_lt_of_le (Nat.two_pow_pos i) (by omega)
  let l := Nat.log 2 (m-t)
  have h4 : i ≤ l := Nat.le_log_of_pow_le (by decide) (by omega)
  have h5 : l < n := Nat.log_lt_of_lt_pow h3.ne' (by omega)
  have h6 : 2^l ≤ m-t := Nat.pow_log_le_self _ h3.ne'
  have h7 : m-t < 2*2^l := by
    rw [←pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨l,h4,h5,⟨y,h,hy.mono le_rfl (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide) (by omega)) _)⟩,m,hm,by omega,by omega,t+2^i,
    Nat.lt_add_of_pos_right (Nat.two_pow_pos _),h1,?_,?_⟩
  · exact fun j hj hj' => S.min'_le _ (mem_filter.mpr ⟨hj,hj'⟩)
  intro z hz' h8
  exact hz z hz' (h8.mono le_rfl (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) (by omega)) _))

end
end
