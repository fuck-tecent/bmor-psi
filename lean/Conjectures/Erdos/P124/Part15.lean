import Conjectures.Erdos.P124.Part14
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPProjSession
open Finset
open scoped Classical
variable {A B Ω : Type*} {D d b : ℕ}

noncomputable def epGeoCost (D K : ℕ) := D * Real.log (2*(24*K)+1:ℝ)

lemma epGeoCost_nn (D K : ℕ) : 0 ≤ epGeoCost D K := by
  apply mul_nonneg (Nat.cast_nonneg _)
  apply Real.log_nonneg
  exact le_add_of_nonneg_left (by positivity)

def epDig.Focus (E : epDig A D) (b : ℕ) (p : epLaw Ω) (W : ℕ → Ω → A)
    (J K : ℕ) : Prop :=
  ∀ i j, 0 < p.w i → 0 < p.w j →
    (b:ℝ)^J * ‖E.image b W 0 J i - E.image b W 0 J j‖ ≤ 20*K

noncomputable def epDig.tail (E : epDig A D) (b : ℕ) (W : ℕ → Ω → A)
    (t n m : ℕ) (i : Ω) : epV D := ((b:ℝ)^n)⁻¹ • E.image b W (t+n) m i

lemma epDig.tail_cell (E : epDig A D) (hb : 0 < b) (W : ℕ → Ω → A)
    (t n m l : ℕ) :
    epCell b (n+l) ∘ E.tail b W t n m = epCell b l ∘ E.image b W (t+n) m := by
  ext i j
  rw [Function.comp_apply,Function.comp_apply,epCell_apply,epCell_apply,tail,Pi.smul_apply,
    smul_eq_mul,pow_add]
  congr 1
  field_simp

lemma epDig.ref_image (E : epDig A D) (b : ℕ)
    (p : epLaw Ω) (W : ℕ → Ω → A) (t n : ℕ) :
    p.Ref (epWin W t n) (E.image b W t n) :=
  fun _ _ _ _ h => congrArg (E.out b t) h

lemma epDig.ref_tail (E : epDig A D) (b : ℕ)
    (p : epLaw Ω) (W : ℕ → Ω → A) (t n m : ℕ) :
    p.Ref (epWin W (t+n) m) (E.tail b W t n m) :=
  fun _ _ _ _ h => congrArg (fun w => ((b:ℝ)^n)⁻¹ • E.out b (t+n) w) h

lemma epDig.ref_cell (E : epDig A D) (b : ℕ)
    (p : epLaw Ω) (W : ℕ → Ω → A) (t n m : ℕ) :
    p.Ref (epWin W t n) (epCell b m ∘ E.image b W t n) :=
  fun _ _ _ _ h => congrArg (fun w => epCell b m (E.out b t w)) h

lemma epDig.tail_norm (E : epDig A D) {K : ℝ} (hk : 0 ≤ K) (he : E.Bounded K)
    (hb : 1 < b) (W : ℕ → Ω → A) (t n m : ℕ) (i : Ω) :
    (b:ℝ)^n * ‖E.tail b W t n m i‖ ≤ 2*K := by
  rw [tail,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ((b:ℝ)^n)⁻¹),
    mul_inv_cancel_left₀ (by positivity : (b:ℝ)^n ≠ 0)]
  exact E.out_bound hk he hb _ _

lemma epDig.trunc (E : epDig A D) {K : ℝ} (hk : 0 ≤ K) (he : E.Bounded K)
    (hb : 1 < b) (W : ℕ → Ω → A) {N n : ℕ} (hn : n ≤ N)
    (t : ℕ) (i j : Ω) :
    (b:ℝ)^n * ‖E.image b W t n i - E.image b W t n j‖ ≤
    (b:ℝ)^n * ‖E.image b W t N i - E.image b W t N j‖ + 4*K := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  let X := E.image b W t n
  let Y := E.tail b W t n m
  have hh : ‖X i-X j‖ ≤ ‖X i+Y i-(X j+Y j)‖ + ‖Y i‖ + ‖Y j‖ := by
    have hg := norm_add_le (X i + Y i - (X j + Y j)) (Y j-Y i)
    rw [show X i + Y i - (X j + Y j) + (Y j-Y i) = X i-X j by abel] at hg
    linarith [norm_sub_le (Y j) (Y i)]
  rw [image_add,image_add]
  change (b:ℝ)^n * ‖X i-X j‖ ≤ (b:ℝ)^n * ‖X i+Y i-(X j+Y j)‖ + 4*K
  have hi : (b:ℝ)^n * ‖Y i‖ ≤ 2*K := E.tail_norm hk he hb W t n m i
  have hj : (b:ℝ)^n * ‖Y j‖ ≤ 2*K := E.tail_norm hk he hb W t n m j
  linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (b:ℝ)^n)]

lemma epDig.focus_prefix (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A}
    {J K : ℕ} (he : E.Bounded K) (hb : 1 < b) (hf : E.Focus b p W J K)
    {t n : ℕ} (ht : t+n ≤ J) {i j : Ω} (hi : 0 < p.w i) (hj : 0 < p.w j)
    (eh : epWin W 0 t i = epWin W 0 t j) :
    (b:ℝ)^n * ‖E.image b W t n i - E.image b W t n j‖ ≤ ((24*K:ℕ):ℝ) := by
  have hg := E.trunc (by positivity) he hb W ht 0 i j
  have hd := E.image_scaled (Nat.zero_lt_of_lt hb) W 0 t n n eh
  rw [Nat.zero_add] at hd
  rw [← hd]
  have hu := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast hb.le : (1:ℝ) ≤ b) ht)
    (norm_nonneg (E.image b W 0 J i - E.image b W 0 J j))
  push_cast
  linarith [hf i j hi hj]

variable [Fintype Ω]

lemma epDig.focus_upper (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A}
    {J K : ℕ} (he : E.Bounded K) (hb : 1 < b) (hf : E.Focus b p W J K)
    {t n : ℕ} (ht : t+n ≤ J) :
    p.H (epCell b n ∘ E.image b W t n) ≤ p.winH W t n - p.winG W t n +
      p.mass * epGeoCost D K := by
  let X := epCell b n ∘ E.image b W t n
  let U := epWin W t n
  let V := epWin W 0 t
  have hx : p.Hc X V ≤ p.mass * epGeoCost D K := by
    have hh := p.Hc_cell_le (E.image b W t n) V
      (fun _ _ hi hj h => E.focus_prefix he hb hf ht hi hj h)
    simpa only [epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using hh
  have h := p.I_of_ref_le U V X (E.ref_cell _ _ _ _ _ _)
  unfold epLaw.I at h
  change p.H X ≤ p.H U - p.Hc U V + _
  linarith

end EPProjSession

section EPProjLower
open Finset
open scoped Classical
variable {A B Ω : Type*} {D d b : ℕ}

lemma epDig.tail_sub (E : epDig A D) (W : ℕ → Ω → A)
    {t n m a : ℕ} (hn : n ≤ a) {i j : Ω} (h : epWin W t a i = epWin W t a j) :
    E.tail b W t n m i - E.tail b W t n m j =
    E.image b W t (n+m) i - E.image b W t (n+m) j := by
  have hh : epWin W t n i = epWin W t n j :=
    epWin_eq.mpr (fun k hk => (epWin_eq.mp h) k (hk.trans_le hn))
  have hg : E.image b W t n i = E.image b W t n j := congrArg (E.out b t) hh
  rw [image_add,image_add,hg,add_sub_add_left_eq_sub]
  rfl

lemma epDig.tail_scaled (E : epDig A D) (hb : 0 < b) (W : ℕ → Ω → A)
    {t n m a r : ℕ} (hn : n ≤ a) (hr : n+m=a+r) (k : ℕ)
    (P : epV D →L[ℝ] epV d) {i j : Ω} (h : epWin W t a i = epWin W t a j) :
    (b:ℝ)^(a+k) * ‖P (E.tail b W t n m i) - P (E.tail b W t n m j)‖ =
    (b:ℝ)^k * ‖(E.project P).image b W (t+a) r i - (E.project P).image b W (t+a) r j‖ := by
  rw [← map_sub,tail_sub E W hn h,hr,map_sub,← (E.project P).image_scaled hb W t a r k h]
  simp only [image,project_out]

variable [Fintype Ω]

lemma epDig.tail_coarse (E : epDig A D) (p : epLaw Ω) {W : ℕ → Ω → A} {K : ℕ}
    (hb : 1 < b) (he : E.Bounded K) {t n m a : ℕ}
    (hn : n ≤ a) (ha : a ≤ n+m) :
    p.Hc (epCell b a ∘ E.tail b W t n m) (epWin W t a) ≤ p.mass * epGeoCost D K := by
  have hd (i j : Ω) (_ : 0 < p.w i) (_ : 0 < p.w j) (h : epWin W t a i = epWin W t a j) :
      (b:ℝ)^a * ‖E.tail b W t n m i - E.tail b W t n m j‖ ≤ ((24*K:ℕ):ℝ) := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ha
    rw [tail_sub E W hn h,hr,image_scaled_prefix E (Nat.zero_lt_of_lt hb) W t a r h]
    refine (E.out_diff (by positivity) he hb _ _ _).trans ?_
    push_cast
    gcongr
    norm_num
  simpa only [epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using p.Hc_cell_le _ _ hd

lemma epDig.tail_fine (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    {t n m a k : ℕ} (ht : t+(n+m) ≤ J) (hn : n ≤ a) (hk : a+k ≤ n+m)
    (P : epV D →L[ℝ] epV d) (hP : ‖P‖ ≤ 2) {s : ℝ}
    (hc : (E.project P).Cap b (t+a) k k (20*K) s) :
    p.Hc (epWin W (t+a) k)
      (epJoint (epWin W t a) (epCell b (a+k) ∘ P ∘ E.tail b W t n m)) ≤
      E.C p W (t+a) k - p.mass*s := by
  apply (E.project P).cap_entropy hv (by omega) hc
  intro i j _ _ h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show a ≤ n+m by omega)
  have he' : (E.project P).Bounded (2*K) :=
    E.project_bounded P he (by linarith [(Nat.cast_nonneg (α:=ℝ) K)])
      (mul_le_mul_of_nonneg_right hP (by positivity))
  have h1 := (E.project P).trunc (by positivity) he' hb W (show k ≤ r by omega) (t+a) i j
  rw [← E.tail_scaled (Nat.zero_lt_of_lt hb) W hn hr k P (congrArg Prod.fst h)] at h1
  have h2 : (b:ℝ)^(a+k) * ‖P (E.tail b W t n m i) - P (E.tail b W t n m j)‖ < 1 :=
    epCell_close (congrArg Prod.snd h)
  have h3 : (1:ℝ) ≤ K := by exact_mod_cast hK
  linarith only [h1,h2,h3]

lemma epDig.tail_lower (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    {t n m a k : ℕ} (ht : t+(n+m) ≤ J) (hn : n ≤ a) (hk : a+k ≤ n+m)
    (P : epV D →L[ℝ] epV d) (hP : ‖P‖ ≤ 2) {s : ℝ}
    (hc : (E.project P).Cap b (t+a) k k (20*K) s) :
    p.Hc (epWin W (t+a) k) (epWin W t a) - E.C p W (t+a) k + p.mass * (s-epGeoCost D K) ≤
    p.Hc (epCell b (a+k) ∘ P ∘ E.tail b W t n m) (epCell b a ∘ E.tail b W t n m) := by
  let X := epCell b (a+k) ∘ P ∘ E.tail b W t n m
  let Y := epCell b a ∘ E.tail b W t n m
  let U := epWin W t a
  let V := epWin W (t+a) k
  have hc' : p.Hc Y U ≤ p.mass * epGeoCost D K := E.tail_coarse p hb he hn (by omega)
  have hf : p.Hc V (epJoint U X) ≤ E.C p W (t+a) k - p.mass*s :=
    E.tail_fine hK hb he hv ht hn hk P hP hc
  have hl : p.Hc V U ≤ p.Hc (epJoint X V) U :=
    p.Hc_le_of_ref ((p.ref_snd _ _).trans (p.ref_snd _ _))
  rw [p.Hc_chain] at hl
  change p.Hc V U - _ + _ ≤ p.Hc X Y
  linarith only [hl,hc',hf,p.Hc_le_change X U Y]

end EPProjLower

section EPProjIncrement
open Finset
open scoped Classical
variable {A B Ω : Type*} {D d b : ℕ}

structure epStep (b d : ℕ) where
  k : ℕ
  l : ℕ
  r : ℕ
  hlr : l ≤ r
  δ : ℝ
  τ : ℝ
  γ : ℝ
  c : ℝ
  s : ℝ
  hd : 0 ≤ δ
  hd' : δ < 1
  hr : (b:ℝ)^k * (((b^l:ℕ):ℝ) * epBrNoise b (d+1) r) ≤ τ
  hγ : 0 ≤ γ
  hcc : 0 ≤ c
  hcγ : γ * epBrMax b (d+1) l ≤ c * epBrInfo b (d+1) r δ

noncomputable def epStep.gap (S : epStep b d) :=
  S.γ * epBrMax b (d+1) S.l + epGridError (d+1) d + S.τ * epGridLoss b (d+1) S.k

noncomputable def epStep.th (S : epStep b d) :=
  epBrThreshold b (d+1) S.l S.δ

def epDig.Steps (E : epDig A (d+1)) (S : epStep b d) (K : ℕ) : Prop :=
  (∀ t, E.Cap b t S.k S.k (20*K) S.s) ∧
  ∀ t (j : Fin (d+1)) (u : epV (d+1)), ‖u‖ ≤ 1 →
    (E.project (epAxis j u)).Cap b t S.k S.k (20*K) (S.s+S.gap-S.k*Real.log b)

lemma epDig.Valid.slice {E : epDig A D} {p : epLaw Ω} {W : ℕ → Ω → A}
    {J : ℕ} (h : E.Valid p W J) (V : Ω → B) (z : B) : E.Valid (p.slice V z) W J :=
  fun i hi => h i ((p.slice_pos V z i).mp hi).2

noncomputable def epDig.snap (E : epDig A D) (b : ℕ) (W : ℕ → Ω → A)
    (t n : ℕ) : Ω → epV D := epSnap b n ∘ E.image b W t n

variable [Fintype Ω]

noncomputable def epDig.net (E : epDig A D) (p : epLaw Ω) (W : ℕ → Ω → A) (t n : ℕ) :=
  p.winH W t n - E.C p W t n

lemma epDig.avg_net (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A}
    {J : ℕ} (hv : E.Valid p W J) {t a k : ℕ} (ht : t+(a+k) ≤ J)
    (V : Ω → B) (hV : p.Ref (epWin W t a) V) (x : ℝ) :
    (∑ z ∈ p.vals V, ((p.slice V z).Hc (epWin W (t+a) k) (epWin W t a) -
      E.C (p.slice V z) W (t+a) k + (p.slice V z).mass*x)) =
    E.net p W t (a+k) - E.net p W t a + p.mass*x := by
  rw [sum_add_distrib,sum_sub_distrib,← p.Hc_joint_eq_sum,
    p.Hc_right_eq_of_ref _ (p.ref_snd V _) (hV.pair (p.ref_refl _)),← sum_mul]
  simp only [C,p.sum_slice_E,epLaw.mass_slice,p.sum_atom]
  rw [net,net,p.winH_chain,E.C_add hv _ _ _ ht]
  unfold C
  ring

lemma epDig.increment (E : epDig A (d+1)) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    {t n m a : ℕ} (ht : t+(n+m) ≤ J) (hn : n ≤ a)
    {S : epStep b d} (hs : E.Steps S K) (hk : a+S.k+S.r ≤ n+m) :
    let A₁ := E.image b W t n
    let B₁ := E.tail b W t n m
    let X := E.snap b W t (n+m)
    E.net p W t (a+S.k) - E.net p W t a + p.mass*(S.s-epGeoCost (d+1) K) +
      S.γ * (p.Hc (epCell b (a+S.k+S.l) ∘ A₁) (epCell b (a+S.k) ∘ A₁) - p.mass*S.th) ≤
    p.Hc (epCell b (a+S.k) ∘ B₁) (epCell b a ∘ B₁) + S.c *
      (p.Ic (epCell b (a+S.k+S.r) ∘ A₁) X (epCell b (a+S.k) ∘ A₁) +
       p.Ic (epCell b (a+S.k+S.r) ∘ A₁) B₁ (epCell b (a+S.k) ∘ A₁)) := by
  intro A₁ B₁ X
  let V := epCell b (a+S.k) ∘ A₁
  let U := epWin W t a
  let Z := epWin W (t+a) S.k
  let F (z : epZ (d+1)) := (p.slice V z).Hc Z U - E.C (p.slice V z) W (t+a) S.k +
    (p.slice V z).mass * (S.s - epGeoCost (d+1) K)
  have hV : p.Ref U V := (epWin_ref p W le_rfl (by omega)).trans (E.ref_cell _ _ _ _ _ _)
  have hh : ∑ z ∈ p.vals V, F z = E.net p W t (a+S.k) - E.net p W t a +
      p.mass*(S.s-epGeoCost (d+1) K) := E.avg_net hv (by omega) V hV _
  have hx (i : Ω) (_ : 0 < p.w i) :
      (b:ℝ)^(a+S.k+S.r) * ‖X i-(A₁ i + B₁ i)‖ ≤ 1 := by
    have hh := epSnap_upper (Nat.zero_lt_of_lt hb) hk (E.image b W t (n+m) i)
    rw [norm_sub_rev]
    exact (show A₁ i + B₁ i = E.image b W t (n+m) i from (E.image_add _ _ _ _ _ _).symm) ▸ hh
  rw [← hh]
  apply p.project_average (Nat.zero_lt_of_lt hb) a S.k S.l S.r S.hd S.hd' S.hr S.hγ S.hcc
    S.hcγ A₁ B₁ X F hx
  · intro z _
    let P := ContinuousLinearMap.id ℝ (epV (d+1))
    have hP : ‖P‖ ≤ 2 := by
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by
        change ‖x‖ ≤ 2*‖x‖
        linarith [norm_nonneg x])
    exact E.tail_lower hK hb he (hv.slice V z) ht hn (by omega) P hP (hs.1 (t+a))
  · intro z _ j u hu
    have hh := E.tail_lower hK hb he (hv.slice V z) ht hn (by omega) (epAxis j u)
      (epAxis_norm j hu) (hs.2 (t+a) j u hu)
    rw [epLaw.mass_slice] at hh
    change F z + p.atom V z * S.gap ≤ (p.slice V z).Hc
      (epCell b (a+S.k) ∘ epAxis j u ∘ B₁) (epCell b a ∘ B₁) + p.atom V z * (S.k*Real.log b)
    unfold F Z U B₁
    rw [epLaw.mass_slice]
    linarith only [hh]

end EPProjIncrement

section EPProjSums
open Finset
open scoped Classical
variable {A B Ω : Type*} [Fintype Ω] {D d b : ℕ}

lemma epBrMax_nn (b D l : ℕ) : 0 ≤ epBrMax b D l := by
  unfold epBrMax
  have := Real.log_natCast_nonneg b
  have := Real.log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
  positivity

lemma epLaw.Hc_grid (p : epLaw Ω) (hp : p.mass = 1) (hb : 0 < b)
    (X : Ω → epV D) {n m : ℕ} (hn : n ≤ m) :
    p.Hc (epCell b m ∘ X) (epCell b n ∘ X) ≤ (m-n:ℝ) * epBrMax b D 1 := by
  rcases hn.eq_or_lt with rfl|hl
  · simp [Hc_self]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := p.Hc_children X b n k hb
  rw [hp,one_mul] at hh
  refine hh.trans ?_
  rw [Nat.cast_add,add_sub_cancel_left,epBrMax,Nat.cast_one,one_mul,mul_left_comm]
  gcongr
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (Real.log_nonneg (by norm_num))
      (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))) le_rfl

lemma epLaw.grid_sum_lo (p : epLaw Ω) (hp : p.mass = 1) (hb : 0 < b)
    (X : Ω → epV D) (n k l T m : ℕ) (ht : T+k+l ≤ m) :
    l * (p.H (epCell b (n+m) ∘ X) - p.H (epCell b n ∘ X) -
      (m-T:ℝ)*epBrMax b D 1) ≤
    ∑ i ∈ range T, p.Hc (epCell b (n+i+k+l) ∘ X) (epCell b (n+i+k) ∘ X) := by
  let G (j : ℕ) := epCell b (n+j+k) ∘ X
  have h (i j : ℕ) (hij : i < j) (_ : j ≤ m-k) :
      p.Hc (G j) (G i) ≤ (j-i:ℝ)*epBrMax b D 1 := by
    refine (p.Hc_grid hp hb X (show n+i+k ≤ n+j+k by omega)).trans_eq ?_
    push_cast
    ring
  have hh := p.sum_Hc_lb G T l (m-k) (by omega)
    (fun _ _ hij _ => p.ref_cell X hb (by omega)) (epBrMax_nn b D 1) h
  have hg (j : ℕ) : G (j+l) = epCell b (n+j+k+l) ∘ X := by
    unfold G
    rw [show n+(j+l)+k = n+j+k+l by omega]
  simp only [hg,show G (m-k) = epCell b (n+m) ∘ X by
    unfold G
    rw [show n+(m-k)+k=n+m by omega],show G 0 = epCell b (n+k) ∘ X by simp [G]] at hh
  refine le_trans ?_ hh
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Nat.cast_sub (by omega : k ≤ m)]
  have he := p.Hc_grid hp hb X (show n ≤ n+k by omega)
  rw [p.Hc_of_ref_eq _ _ (p.ref_cell X hb (by omega)),Nat.cast_add] at he
  linarith only [he]

lemma epLaw.grid_sum_hi (p : epLaw Ω) (hb : 0 < b) (X : Ω → epV D)
    (n k T m : ℕ) (ht : T+k ≤ m) :
    ∑ i ∈ range T, p.Hc (epCell b (n+i+k) ∘ X) (epCell b (n+i) ∘ X) ≤
      k * p.H (epCell b (n+m) ∘ X) := by
  simpa only [Nat.add_assoc] using
    p.sum_Hc_ub (fun j => epCell b (n+j) ∘ X) T k m ht
      (fun _ _ hij _ => p.ref_cell X hb (by omega))

lemma epLaw.grid_sum_I (p : epLaw Ω) (hb : 0 < b) (X : Ω → epV D)
    (Y : Ω → A) (Z : Ω → B) (hz : ∀ j, p.Ref Z (epCell b j ∘ X))
    (n k r T : ℕ) :
    ∑ i ∈ range T, p.Ic (epCell b (n+i+k+r) ∘ X) Y (epCell b (n+i+k) ∘ X) ≤
      r * p.Ic Z Y (epCell b n ∘ X) := by
  let G (j : ℕ) := epCell b (n+j+k) ∘ X
  have hh := p.sum_Ic_ub G Y Z T r (T+r) le_rfl
    (fun _ _ hij _ => p.ref_cell X hb (by omega)) (fun _ _ => hz _)
  have hg (j : ℕ) : G (j+r) = epCell b (n+j+k+r) ∘ X := by
    unfold G
    rw [show n+(j+r)+k = n+j+k+r by omega]
  simp only [hg,show G 0 = epCell b (n+k) ∘ X by simp [G]] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [p.Ic_of_ref_eq _ _ _ (hz _),p.Ic_of_ref_eq _ _ _ (hz _)]
  exact sub_le_sub (p.Hc_antitone _ (p.ref_cell X hb (by omega))) le_rfl

noncomputable def epCostBound (A : Type*) [Fintype A] (K : ℕ) :=
  Real.log (Fintype.card A) + K

lemma epCostBound_nn (A : Type*) [Fintype A] (K : ℕ) : 0 ≤ epCostBound A K :=
  (add_nonneg) (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

lemma epDig.net_sum_lo [Fintype A] [Nonempty A] (E : epDig A D)
    {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (he : E.Bounded K) (hv : E.Valid p W J)
    {t n m k T : ℕ} (ht : t+(n+m) ≤ J) (hk : T+k ≤ m) :
    k * (E.net p W t (n+m) - E.net p W t n - (m-T:ℝ)*epCostBound A K) ≤
      ∑ i ∈ range T, (E.net p W t (n+i+k) - E.net p W t (n+i)) := by
  let F (i : ℕ) := E.net p W t (n+i)
  have hh (i j : ℕ) (hij : i ≤ j) (hj : j ≤ m) : F j - F i ≤ (j-i:ℝ)*epCostBound A K := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
    have hc := E.C_add hv t (n+i) l (by omega)
    have ha := (abs_le.mp (E.C_abs hp he hv (t+(n+i)) l (by omega))).1
    have hb := p.winH_step W hp t (n+i) (n+(i+l)) (by omega)
    unfold F net epCostBound
    rw [Nat.add_assoc n i l] at hc
    push_cast at hb ⊢
    linarith only [hb,hc,ha]
  simpa only [F,Nat.add_zero,Nat.add_assoc] using
    ep_sum_diff_lb F T k m hk (epCostBound_nn A K) hh

end EPProjSums

section EPProjAggregate
open Finset
open scoped Classical
variable {A Ω : Type*} [Fintype Ω] {D d b : ℕ}

lemma epDig.aggregate [Fintype A] [Nonempty A] (E : epDig A (d+1))
    {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    {t n m T : ℕ} (ht : t+(n+m) ≤ J) {S : epStep b d}
    (hs : E.Steps S K) (hk : T+S.k+S.r ≤ m) :
    let A₁ := E.image b W t n
    let B₁ := E.tail b W t n m
    let X := E.snap b W t (n+m)
    let Z := epWin W t n
    S.k * (E.net p W t (n+m) - E.net p W t n - (m-T:ℝ)*epCostBound A K) +
      T * (S.s-epGeoCost (d+1) K) +
      S.γ * (S.l * (p.H (epCell b (n+m) ∘ A₁) - p.H (epCell b n ∘ A₁) -
        (m-T:ℝ)*epBrMax b (d+1) 1) - T*S.th) ≤
    S.k*p.H (epCell b (n+m) ∘ B₁) + S.c *
      (S.r * p.Ic Z X (epCell b n ∘ A₁) + S.r * p.Ic Z B₁ (epCell b n ∘ A₁)) := by
  intro A₁ B₁ X Z
  have hb' := Nat.zero_lt_of_lt hb
  have hh (i : ℕ) (hi : i ∈ range T) := E.increment hK hb he hv ht
    (Nat.le_add_right n i) hs (by have := mem_range.mp hi; omega)
  have hg := sum_le_sum hh
  simp only [hp,one_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,
    sum_sub_distrib] at hg
  rw [← sum_sub_distrib] at hg
  refine le_trans ?_ (hg.trans ?_)
  · refine add_le_add (add_le_add (E.net_sum_lo hp he hv ht (by omega)) le_rfl)
      (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) S.hγ)
    exact p.grid_sum_lo hp hb' A₁ n S.k S.l T m (by have := S.hlr; omega)
  · refine add_le_add (p.grid_sum_hi hb' B₁ n S.k T m (by omega))
      (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) S.hcc)
    · exact p.grid_sum_I hb' A₁ X Z (fun _ => E.ref_cell _ _ _ _ _ _) n S.k S.r T
    · exact p.grid_sum_I hb' A₁ B₁ Z (fun _ => E.ref_cell _ _ _ _ _ _) n S.k S.r T

noncomputable def epDig.deficit (E : epDig A D) (p : epLaw Ω)
    (W : ℕ → Ω → A) (ρ : ℝ) (t n : ℕ) :=
  E.C p W t n - p.winG W t n - ρ*n

lemma epDig.deficit_add (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {J : ℕ}
    (hv : E.Valid p W J) (ρ : ℝ) (t n m : ℕ) (ht : t+(n+m) ≤ J) :
    E.deficit p W ρ t (n+m) = E.deficit p W ρ t n + E.deficit p W ρ (t+n) m := by
  unfold deficit
  rw [E.C_add hv _ _ _ ht,p.winG_add,Nat.cast_add]
  ring

def epDig.Rate (E : epDig A D) (b K : ℕ) (ρ C : ℝ) : Prop :=
  ∀ t n, E.Cap b t n n (20*K) (ρ*n-C)

lemma epDig.deficit_lower (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C)
    {t n : ℕ} (ht : t+n ≤ J) :
    -(C+epGeoCost D K) ≤ E.deficit p W ρ t n := by
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hl := E.cell_lower hv ht (hc t n) (by linarith)
  have hu := E.focus_upper he hb hf ht
  rw [hp,one_mul] at hl hu
  unfold deficit
  linarith only [hl,hu]

lemma epDig.deficit_gap (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C)
    {t n m : ℕ} (ht : t+(n+m) ≤ J) {σ : ℝ} (hg : E.Cap b t n (n+m) 1 (σ*n)) :
    (σ-ρ)*n - E.deficit p W ρ t (n+m) - C - 2*epGeoCost D K ≤
    p.H (epCell b (n+m) ∘ E.image b W t n) - p.H (epCell b n ∘ E.image b W t n) := by
  have hl := E.cell_lower hv (by omega) hg le_rfl
  have hu := E.focus_upper he hb hf (show t+n ≤ J by omega)
  rw [hp,one_mul] at hl hu
  have hm := E.deficit_lower hp hK hb he hv hf hc (show t+n+m ≤ J by omega)
  rw [E.deficit_add hv _ _ _ _ ht]
  unfold deficit at hm ⊢
  linarith only [hl,hu,hm]

end EPProjAggregate

section EPProjInfo
open Finset
open scoped Classical
variable {A B Ω : Type*} [Fintype Ω] {D d b : ℕ}

noncomputable def epLaw.cut (p : epLaw Ω) (W : ℕ → Ω → A) (t n m : ℕ) :=
  p.I (epWin W t n) (epWin W (t+n) m)

lemma epLaw.cut_nn (p : epLaw Ω) (W : ℕ → Ω → A) (t n m : ℕ) :
    0 ≤ p.cut W t n m := p.I_nn _ _

omit [Fintype Ω] in
lemma epDig.snap_close (E : epDig A D) (hb : 0 < b) (W : ℕ → Ω → A)
    {t n l : ℕ} (hl : l ≤ n) {i j : Ω} (h : E.snap b W t n i = E.snap b W t n j) :
    (b:ℝ)^l * ‖E.image b W t n i - E.image b W t n j‖ < 1 := by
  apply epCell_close
  apply epCell_refines hb hl
  simpa only [snap,Function.comp_apply,epCell_snap hb] using congrArg (epCell b n) h

lemma epDig.snap_prefix (E : epDig A D) (p : epLaw Ω) {W : ℕ → Ω → A} {K : ℕ}
    (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (t n m : ℕ) :
    p.Hc (epCell b n ∘ E.image b W t n) (E.snap b W t (n+m)) ≤ p.mass * epGeoCost D K := by
  have hd (i j : Ω) (_ : 0 < p.w i) (_ : 0 < p.w j)
      (h : E.snap b W t (n+m) i = E.snap b W t (n+m) j) :
      (b:ℝ)^n * ‖E.image b W t n i - E.image b W t n j‖ ≤ ((24*K:ℕ):ℝ) := by
    have hh := E.trunc (by positivity) he hb W (Nat.le_add_right n m) t i j
    have hh' := E.snap_close (Nat.zero_lt_of_lt hb) W (Nat.le_add_right n m) h
    have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
    push_cast
    linarith only [hh,hh',hK']
  simpa only [epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using p.Hc_cell_le _ _ hd

lemma epDig.snap_tail (E : epDig A D) (p : epLaw Ω) {W : ℕ → Ω → A} {K : ℕ}
    (hK : 1 ≤ K) (hb : 1 < b) (t n m : ℕ) :
    p.Hc (epCell b (n+m) ∘ E.tail b W t n m)
      (epJoint (epWin W t n) (E.snap b W t (n+m))) ≤ p.mass * epGeoCost D K := by
  let V := epJoint (epWin W t n) (E.snap b W t (n+m))
  have hd (i j : Ω) (_ : 0 < p.w i) (_ : 0 < p.w j) (h : V i = V j) :
      (b:ℝ)^(n+m) * ‖E.tail b W t n m i - E.tail b W t n m j‖ ≤ ((24*K:ℕ):ℝ) := by
    rw [tail_sub E W le_rfl (congrArg Prod.fst h)]
    refine (E.snap_close (Nat.zero_lt_of_lt hb) W le_rfl (congrArg Prod.snd h)).le.trans ?_
    exact_mod_cast (show 1 ≤ 24*K by omega)
  simpa only [epGeoCost,Nat.cast_mul,Nat.cast_ofNat] using p.Hc_cell_le _ _ hd

lemma epLaw.Hc_three (p : epLaw Ω) (X : Ω → A) (Y : Ω → B) :
    p.Hc X Y = p.H X - p.H Y + p.Hc Y X := by
  rw [epLaw.Hc,p.H_joint_swap,p.H_chain]
  ring

lemma epDig.snap_info (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C)
    {t n m : ℕ} (ht : t+(n+m) ≤ J) :
    p.Ic (epWin W t n) (E.snap b W t (n+m)) (epCell b n ∘ E.image b W t n) ≤
      E.deficit p W ρ t (n+m) + 2*C + 3*epGeoCost D K := by
  let X := E.snap b W t (n+m)
  let Y := epCell b n ∘ E.image b W t n
  let Z := epWin W t n
  let V := epCell b (n+m) ∘ E.tail b W t n m
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hx : p.H X ≤ p.winH W t (n+m) - p.winG W t (n+m) + p.mass * epGeoCost D K :=
    (p.H_le_of_ref (show p.Ref (epCell b (n+m) ∘ E.image b W t (n+m)) X from
      fun _ _ _ _ h => congrArg (epCorner b (n+m)) h)).trans (E.focus_upper he hb hf ht)
  have hy : p.winH W t n - E.C p W t n + p.mass*(ρ*n-C) ≤ p.H Y :=
    E.cell_lower hv (by omega) (hc t n) (by linarith)
  have hv₁ : p.winH W (t+n) m - E.C p W (t+n) m + p.mass*(ρ*m-C) ≤ p.H V := by
    unfold V
    rw [tail_cell E (Nat.zero_lt_of_lt hb)]
    exact E.cell_lower hv (by omega) (hc _ m) (by linarith)
  have hy₁ : p.Hc Y X ≤ p.mass * epGeoCost D K := E.snap_prefix p hK hb he _ _ _
  have hv₂ : p.Hc V (epJoint Z X) ≤ p.mass * epGeoCost D K := E.snap_tail p hK hb _ _ _
  have hv₃ : p.Hc V Z ≤ p.Hc X Z + p.Hc V (epJoint Z X) := by
    rw [← p.Hc_chain]
    exact p.Hc_le_of_ref ((p.ref_snd _ _).trans (p.ref_snd _ _))
  have hv₄ : p.H V - p.Hc V Z ≤ p.winH W t n + p.winH W (t+n) m - p.winH W t (n+m) := by
    rw [← p.winH_I]
    have hV : p.Ref (epWin W (t+n) m) V :=
      fun i j hi hj h => congrArg (epCell b (n+m)) (E.ref_tail b p W t n m i j hi hj h)
    change p.I V Z ≤ p.I Z _
    rw [p.I_symm V Z]
    exact p.I_le_of_ref _ hV
  rw [hp,one_mul] at hx hy hv₁ hy₁ hv₂
  change p.Ic Z X Y ≤ _
  rw [p.Ic_of_ref_eq Z X Y (E.ref_cell _ _ _ _ _ _),p.Hc_three X Y,deficit,
    E.C_add hv _ _ _ ht,Nat.cast_add]
  linarith only [hx,hy,hv₁,hy₁,hv₂,hv₃,hv₄]

lemma epDig.tail_info (E : epDig A D) (p : epLaw Ω) (W : ℕ → Ω → A) (b t n m : ℕ) :
    p.Ic (epWin W t n) (E.tail b W t n m) (epCell b n ∘ E.image b W t n) ≤ p.cut W t n m :=
  (p.Ic_le_of_ref _ _ _ (E.ref_cell _ _ _ _ _ _)).trans (p.I_le_of_ref _ (E.ref_tail b p W t n m))

end EPProjInfo

section EPProjBalance
open Finset
open scoped Classical
variable {A Ω : Type*} [Fintype Ω] {D d b : ℕ}

noncomputable def epDig.bill (E : epDig A D) (p : epLaw Ω) (W : ℕ → Ω → A)
    (ρ C : ℝ) (K t n m : ℕ) :=
  E.deficit p W ρ t (n+m) + p.cut W t n m + C + epGeoCost D K

lemma epDig.bill_nn (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C)
    {t n m : ℕ} (ht : t+(n+m) ≤ J) : 0 ≤ E.bill p W ρ C K t n m := by
  unfold bill
  linarith only [E.deficit_lower hp hK hb he hv hf hc ht,p.cut_nn W t n m]

lemma epDig.tail_excess (E : epDig A D) {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C)
    {t n m : ℕ} (ht : t+(n+m) ≤ J) :
    p.H (epCell b (n+m) ∘ E.tail b W t n m) - E.net p W t (n+m) + E.net p W t n ≤
      E.bill p W ρ C K t n m + epGeoCost D K + ρ*m := by
  have hh := E.focus_upper he hb hf (show t+n+m ≤ J by omega)
  rw [hp,one_mul] at hh
  have ha := E.deficit_lower hp hK hb he hv hf hc (show t+n ≤ J by omega)
  rw [tail_cell E (Nat.zero_lt_of_lt hb),bill,epLaw.cut,p.winH_I,deficit,net,net,
    E.C_add hv _ _ _ ht,p.winG_add,Nat.cast_add]
  unfold deficit at ha
  linarith only [ha,hh]

noncomputable def epStep.gain (S : epStep b d) (R : ℕ) (σ ρ G : ℝ) :=
  S.γ * S.l * (σ-ρ) + R*(S.s-G-S.γ*S.th-S.k*ρ)

noncomputable def epStep.inflation (S : epStep b d) :=
  (S.k:ℝ) + S.γ*S.l + S.c*S.r

noncomputable def epStep.startup (S : epStep b d) (G C A : ℝ) :=
  (S.k+S.r:ℝ) * (S.k*A + S.s - G - S.γ*S.th + S.γ*S.l * epBrMax b (d+1) 1) +
  G*(S.k+S.γ*S.l) + S.c*S.r*(C+2*G)

lemma epStep.inflation_nn (S : epStep b d) : 0 ≤ S.inflation := by
  unfold inflation
  have := S.hγ
  have := S.hcc
  positivity

lemma epStep.gain_ge (S : epStep b d) (R : ℕ) (σ G : ℝ) {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    S.gain R σ ρ' G ≤ S.gain R σ ρ G := by
  unfold gain
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) S.k)
  have := S.hγ
  gcongr

lemma epStep.balance (S : epStep b d) {σ ρ G C A T n m R U Z H H' X Y : ℝ}
    (ht : m-T = S.k+S.r) (hm : m=R*n)
    (h : S.k * (Z - (m-T)*A) + T * (S.s-G) +
      S.γ * (S.l * (H - (m-T)*epBrMax b (d+1) 1) - T*S.th) ≤
      S.k*H' + S.c*(S.r*X + S.r*Y))
    (hA : (σ-ρ)*n-U-G ≤ H) (hB : H'-Z ≤ U+G+ρ*m)
    (hI : X+Y ≤ U+C+2*G) :
    (S.γ * S.l * (σ-ρ) + R*(S.s-G-S.γ*S.th-S.k*ρ))*n ≤
      S.inflation * U + S.startup G C A := by
  unfold inflation startup
  rw [← ht]
  have h1 := mul_le_mul_of_nonneg_left hA (mul_nonneg S.hγ (Nat.cast_nonneg (α:=ℝ) S.l))
  have h2 := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α:=ℝ) S.k)
  have h3 := mul_le_mul_of_nonneg_left hI (mul_nonneg S.hcc (Nat.cast_nonneg (α:=ℝ) S.r))
  rw [hm] at h h2 ⊢
  linarith only [h1,h2,h3,h]

lemma epDig.balance [Fintype A] [Nonempty A] (E : epDig A (d+1))
    {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C)
    {t n R : ℕ} (ht : t+(n+R*n) ≤ J) {S : epStep b d}
    (hs : E.Steps S K) (hk : S.k+S.r ≤ R*n)
    {σ : ℝ} (hg : E.Cap b t n (n+R*n) 1 (σ*n)) :
    S.gain R σ ρ (epGeoCost (d+1) K) * n ≤
      S.inflation * E.bill p W ρ C K t n (R*n) +
      S.startup (epGeoCost (d+1) K) C (epCostBound A K) := by
  let T := R*n-(S.k+S.r)
  have heq : ((R*n:ℕ):ℝ)-T = (S.k:ℝ)+S.r := by
    rw [← Nat.cast_add,← Nat.cast_sub (by unfold T; omega : T ≤ R*n)]
    exact_mod_cast (show R*n-T=S.k+S.r by unfold T; omega)
  have hh := E.aggregate hp hK hb he hv ht hs (show T+S.k+S.r ≤ R*n by unfold T; omega)
  refine S.balance heq (Nat.cast_mul R n) hh ?_ ?_ ?_
  · unfold bill
    linarith only [E.deficit_gap hp hK hb he hv hf hc ht hg, p.cut_nn W t n (R*n)]
  · rw [← sub_add]
    exact E.tail_excess hp hK hb he hv hf hc ht
  · unfold bill
    linarith only [E.snap_info hp hK hb he hv hf hc ht, E.tail_info p W b t n (R*n)]

end EPProjBalance

section EPProjBill
open Finset
open scoped Classical
variable {A Ω : Type*} [Fintype Ω] {D d b : ℕ}

lemma ep_window_sum_le (F : ℕ → ℕ → ℝ) {J T N : ℕ} (hJ : J=T+N) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ t n, t+n ≤ J → |F t n| ≤ n*B)
    (ha : ∀ t n, t+n ≤ J → F 0 (t+n) = F 0 t + F t n) :
    ∑ t ∈ range T, F t N ≤ N * (F 0 J + 2*N*B) := by
  let f := F 0
  have hh (t : ℕ) (ht : t ∈ range T) : F t N = f (t+N) - f t := by
    have := mem_range.mp ht
    rw [show f (t+N) = _ from ha t N (by omega)]
    exact (add_sub_cancel_left _ _).symm
  have hl (i : ℕ) (hi : i < N) : -(N:ℝ)*B ≤ f i := by
    rw [neg_mul]
    exact (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hb)).trans
      (abs_le.mp (hu 0 i (by omega))).1
  have hr (i : ℕ) (hi : i < N) : f (T+i) ≤ F 0 J + N*B := by
    have he := ha (T+i) (N-i) (by omega)
    rw [show T+i+(N-i) = J by omega] at he
    have hg := (abs_le.mp (hu (T+i) (N-i) (by omega))).1
    have hk := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le N i) : ((N-i:ℕ):ℝ) ≤ N) hb
    unfold f
    linarith only [he,hg,hk]
  rw [sum_congr rfl hh]
  exact (ep_sum_diff_ub f T N _ _ hl hr).trans_eq (by ring)

lemma epDig.deficit_abs [Fintype A] [Nonempty A] (E : epDig A D)
    {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (he : E.Bounded K) (hv : E.Valid p W J)
    (ρ : ℝ) (t n : ℕ) (ht : t+n ≤ J) :
    |E.deficit p W ρ t n| ≤ n*(epCostBound A K + |ρ|) := by
  have hh := E.C_abs hp he hv t n ht
  have hg := abs_of_nonneg (p.winG_nn W t n)
  have hl := (p.winG_le W t n).trans (p.winH_le W hp t n)
  refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans ?_)
  rw [hg,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),epCostBound]
  linarith only [hh,hl]

lemma epDig.bill_sum [Fintype A] [Nonempty A] (E : epDig A D)
    {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (he : E.Bounded K) (hv : E.Valid p W J)
    {ρ C : ℝ} (hc : 0 ≤ C) {T n m : ℕ} (hJ : J=T+(n+m)) :
    ∑ t ∈ range T, E.bill p W ρ C K t n m ≤
      (n+m:ℝ) * (E.deficit p W ρ 0 J + 2*(n+m:ℝ)*(epCostBound A K + |ρ|)) +
      (∑ t ∈ range J, p.cut W t n m) + J*(C+epGeoCost D K) := by
  have ha (t l : ℕ) (ht : t+l ≤ J) :
      E.deficit p W ρ 0 (t+l) = E.deficit p W ρ 0 t + E.deficit p W ρ t l := by
    simpa only [zero_add] using E.deficit_add hv ρ 0 t l (by omega)
  have hh := ep_window_sum_le (E.deficit p W ρ) hJ
    (add_nonneg (epCostBound_nn A K) (abs_nonneg _)) (E.deficit_abs hp he hv ρ) ha
  rw [Nat.cast_add] at hh
  have ht : T ≤ J := by omega
  have hi := sum_le_sum_of_subset_of_nonneg (range_mono ht)
    (fun t _ _ => p.cut_nn W t n m)
  have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (T:ℝ) ≤ J)
    (add_nonneg hc (epGeoCost_nn D K))
  simp only [bill,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [hh,hi,hc']

end EPProjBill

section EPProjSmall
open Finset
open scoped Classical
variable {A Ω : Type*} [Fintype Ω] {D d b : ℕ}

def epDig.Guard (E : epDig A D) (b R J n : ℕ) (σ : ℝ) : Prop :=
  ∃ G : Finset ℕ, G ⊆ range (J-(n+R*n)) ∧ J ≤ 2*G.card ∧
    ∀ t ∈ G, E.Cap b t n (n+R*n) 1 (σ*n)

lemma epDig.bill_small [Fintype A] [Nonempty A] (E : epDig A D)
    {p : epLaw Ω} {W : ℕ → Ω → A} {K J : ℕ}
    (hp : p.mass = 1) (hK : 1 ≤ K) (hb : 1 < b) (he : E.Bounded K) (hv : E.Valid p W J)
    (hf : E.Focus b p W J K) {ρ C : ℝ} (hc : E.Rate b K ρ C) (hC : 0 ≤ C)
    {δ σ : ℝ} (hδ : 0 < δ) (hD : E.deficit p W ρ 0 J ≤ δ*J)
    {n R : ℕ} (hJ : n+R*n < J) (hg : E.Guard b R J n σ)
    (hi : ∑ t ∈ range J, p.cut W t n (R*n) ≤ δ*((R+1:ℕ):ℝ)*n*J)
    (hn : C+epGeoCost D K ≤ δ*n)
    (hl : 2*((R+1:ℕ):ℝ)*n*(epCostBound A K + |ρ|) ≤ δ*J) :
    ∃ t, t+(n+R*n) ≤ J ∧ E.Cap b t n (n+R*n) 1 (σ*n) ∧
      E.bill p W ρ C K t n (R*n) ≤ 8*δ*((R+1:ℕ):ℝ)*n := by
  let T := J-(n+R*n)
  have ht : J = T+(n+R*n) := (Nat.sub_add_cancel hJ.le).symm
  obtain ⟨G,hG,hg,hc'⟩ := hg
  let F (t : ℕ) := E.bill p W ρ C K t n (R*n)
  have hh (t : ℕ) (ht' : t ∈ range T) (_ : t ∉ G) : 0 ≤ F t :=
    E.bill_nn hp hK hb he hv hf hc (by have := mem_range.mp ht'; omega)
  have hs : ∑ t ∈ G, F t ≤ 4*δ*((R+1:ℕ):ℝ)*n*J := by
    refine (sum_le_sum_of_subset_of_nonneg hG hh).trans ((E.bill_sum hp he hv hC ht).trans ?_)
    have hl' : 2*(n+↑(R*n):ℝ)*(epCostBound A K + |ρ|) ≤ δ*J := by
      push_cast at hl ⊢
      linarith only [hl]
    have hn' : C+epGeoCost D K ≤ δ*(n+↑(R*n):ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hδ.le)
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hD hl')
      (by positivity : 0 ≤ (n+↑(R*n):ℝ))
    have h2 := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α:=ℝ) J)
    push_cast at h1 h2 hi ⊢
    linarith only [h1,h2,hi]
  have hgs : (J:ℝ) ≤ 2*G.card := by exact_mod_cast hg
  have ha := mul_le_mul_of_nonneg_left hgs (by positivity : 0 ≤ 4*δ*((R+1:ℕ):ℝ)*n)
  have hne : G.Nonempty := card_pos.mp (by omega)
  by_contra! h
  have hr (t : ℕ) (ht' : t ∈ G) : 8*δ*((R+1:ℕ):ℝ)*n < F t :=
    h t (by have := mem_range.mp (hG ht'); omega) (hc' t ht')
  have ht' := sum_lt_sum_of_nonempty hne hr
  rw [sum_const,nsmul_eq_mul] at ht'
  linarith only [ha,hs,ht']

def epDig.Fine (E : epDig A D) (b R : ℕ) (σ : ℝ) (M : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ n ≥ M, ∀ J ≥ L n, E.Guard b R J n σ

lemma ep_choose_ceil {a : ℝ} (ha : 0 < a) (b : ℝ) : ∃ n : ℕ, b < a*n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
  exact ⟨n,by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hn⟩

open Filter

lemma ep_eventually_scalar {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b < a*n := by
  obtain ⟨m,hm⟩ := ep_choose_ceil ha b
  exact (eventually_ge_atTop m).mono fun n hn =>
    hm.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) ha.le)

lemma epDig.bill_eventually (A : Type*) [Fintype A] [Nonempty A] (D K b R : ℕ)
    (ρ C σ : ℝ) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) (L : ℕ → ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ (E : epDig A D) (p : epLaw (Fin J → A))
      (W : ℕ → (Fin J → A) → A),
    p.mass = 1 → 1 ≤ K → 1 < b → E.Bounded K → E.Valid p W J →
    E.Focus b p W J K → E.Rate b K ρ C → 0 ≤ C → epPadded W J →
    E.deficit p W ρ 0 J ≤ δ*J → E.Fine b R σ M L →
    ∃ n ≥ M, ∃ t, t+(n+R*n) ≤ J ∧ E.Cap b t n (n+R*n) 1 (σ*n) ∧
      E.bill p W ρ C K t n (R*n) ≤ 8*δ*((R+1:ℕ):ℝ)*n := by
  obtain ⟨u,hu⟩ := ep_choose_ceil hδ (C+epGeoCost D K)
  obtain ⟨H,hH⟩ := ep_choose_ceil hδ (Real.log (Fintype.card A))
  rw [mul_comm δ] at hH
  let m := M+u+1
  let N (i : ℕ) := (R+1)^i*m
  have hall : ∀ᶠ J : ℕ in atTop, ∀ i ∈ range H,
      N i+R*N i < J ∧ L (N i) ≤ J ∧
      2*((R+1:ℕ):ℝ)*N i*(epCostBound A K + |ρ|) < δ*J := by
    rw [eventually_all_finset]
    intro i _
    exact (eventually_gt_atTop _).and ((eventually_ge_atTop _).and (ep_eventually_scalar hδ _))
  filter_upwards [hall,eventually_gt_atTop (0:ℕ)] with J hJ hJ'
  intro E p W hp hK hb he hv hf hc hC hz hD hg
  obtain ⟨i,hi,hi'⟩ := p.sum_I_scale W hp hz hJ' R hH (show 0 < m by unfold m; omega)
  have hn : m ≤ N i := Nat.le_mul_of_pos_left _ (by positivity)
  have hn' : M ≤ N i := by unfold m at hn; omega
  obtain ⟨ht,hl,hr⟩ := hJ i (mem_range.mpr hi)
  exact ⟨N i,hn',E.bill_small hp hK hb he hv hf hc hC hδ hD ht
    (hg _ hn' J hl) hi' (hu.le.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by unfold m at hn; omega)) hδ.le)) hr.le⟩

end EPProjSmall

section EPProjWitness
open Finset
open scoped Classical
variable {A : Type*} {D d b : ℕ}

noncomputable def epPad (J : ℕ) (u : A) (t : ℕ) (x : Fin J → A) : A :=
  if h : t < J then x ⟨t,h⟩ else u

lemma epPad_win (J : ℕ) (u : A) : epWin (epPad J u) 0 J = id := by
  ext i j
  simp [epWin,epPad]

lemma epPad_padded (J : ℕ) (u : A) : epPadded (epPad J u) J :=
  fun t ht i j => by simp [epPad,not_lt.mpr ht]

noncomputable def epDig.law (E : epDig A D) {J : ℕ} (U : Finset (Fin J → A)) :
    epLaw (Fin J → A) :=
  ⟨fun x => if x ∈ U then E.weight 0 x else 0,
    fun x => by split <;> simp [E.weight_nn]⟩

lemma epDig.law_mass [Fintype A] (E : epDig A D) {J : ℕ} (U : Finset (Fin J → A)) :
    (E.law U).mass = ∑ x ∈ U, E.weight 0 x := by
  unfold epLaw.mass law
  simp only [← sum_filter]
  rw [show univ.filter (fun x => x ∈ U) = U by ext; simp]

lemma epDig.law_pos (E : epDig A D) {J : ℕ} {U : Finset (Fin J → A)} {x : Fin J → A} :
    0 < (E.law U).w x ↔ x ∈ U ∧ 0 < E.weight 0 x := by
  by_cases h : x ∈ U <;> simp [law,h]

lemma epDig.law_deficit [Fintype A] (E : epDig A D) {J : ℕ} (u : A)
    {U : Finset (Fin J → A)} (h : 0 < (E.law U).mass) (ρ : ℝ) :
    E.deficit (E.law U).norm (epPad J u) ρ 0 J = -Real.log (E.law U).mass - ρ*J := by
  let p := E.law U
  rw [deficit,epLaw.winG_start,epLaw.winH,epPad_win,epLaw.H,p.mass_norm h,
    C,← p.norm.E_sub]
  have hh : -Real.log p.mass = p.norm.E (fun _ => -Real.log p.mass) := by
    rw [epLaw.E_const,p.mass_norm h,one_mul]
  rw [hh]
  congr 1
  apply p.norm.E_congr
  intro i hi
  obtain ⟨hi',hw⟩ := E.law_pos.mp ((p.norm_pos h i).mp hi)
  have he : p.norm.w i = p.mass⁻¹ * E.weight 0 i := by
    change p.mass⁻¹ * p.w i = _
    simp [p,law,hi']
  rw [cost,epPad_win,epLaw.atom_id,id_eq,he,Real.log_mul (by positivity) hw.ne',
    Real.log_inv,Real.log_one]
  ring

lemma epDig.witness [Fintype A] [Nonempty A] (E : epDig A D) {J K : ℕ} {ρ δ : ℝ}
    (h : ¬ E.Cap b 0 J J (20*K) ((ρ+δ)*J)) :
    ∃ (p : epLaw (Fin J → A)) (W : ℕ → (Fin J → A) → A),
      p.mass = 1 ∧ E.Valid p W J ∧ E.Focus b p W J K ∧ epPadded W J ∧
        E.deficit p W ρ 0 J ≤ δ*J := by
  unfold Cap at h
  push Not at h
  obtain ⟨U,hU,hu⟩ := h
  obtain ⟨u⟩ := ‹Nonempty A›
  rw [← E.law_mass] at hu
  let p := E.law U
  have hp : 0 < p.mass := (Real.exp_pos _).trans hu
  refine ⟨p.norm,epPad J u,p.mass_norm hp,?_,?_,epPad_padded J u,?_⟩
  · intro i hi t ht
    have hh := (E.law_pos.mp ((p.norm_pos hp i).mp hi)).2
    simpa [epPad,ht] using (E.weight_pos_iff 0 i).mp hh ⟨t,ht⟩
  · intro i j hi hj
    rw [image,image,epPad_win,id_eq,id_eq]
    exact hU i (E.law_pos.mp ((p.norm_pos hp i).mp hi)).1 j
      (E.law_pos.mp ((p.norm_pos hp j).mp hj)).1
  · rw [E.law_deficit u hp]
    have hh := (Real.lt_log_iff_exp_lt hp).mpr hu
    unfold p at hh
    linarith only [hh]

def epDig.shift (E : epDig A D) (t : ℕ) : epDig A D :=
  ⟨fun i a => E.w (t+i) a,fun _ _ => E.nn _ _,fun i a => E.v (t+i) a⟩

lemma epDig.Bounded.shift {E : epDig A D} {K : ℝ} (h : E.Bounded K) (t : ℕ) :
    (E.shift t).Bounded K := ⟨fun _ _ => h.1 _ _,fun _ _ => h.2 _ _⟩

lemma epDig.shift_project (E : epDig A D) (P : epV D →L[ℝ] epV d) (t : ℕ) :
    (E.shift t).project P = (E.project P).shift t := rfl

lemma epDig.shift_weight (E : epDig A D) (s t : ℕ) {n : ℕ} (x : Fin n → A) :
    (E.shift s).weight t x = E.weight (s+t) x := by simp only [shift,weight,Nat.add_assoc]

lemma epDig.shift_out (E : epDig A D) (s b t : ℕ) {n : ℕ} (x : Fin n → A) :
    (E.shift s).out b t x = E.out b (s+t) x := by simp only [shift,out,Nat.add_assoc]

lemma epDig.shift_cap (E : epDig A D) (s b t n l : ℕ) (R α : ℝ) :
    (E.shift s).Cap b t n l R α ↔ E.Cap b (s+t) n l R α := by
  simp only [Cap, Small, shift_out, shift_weight]

lemma epDig.Rate.shift {E : epDig A D} {K : ℕ} {ρ C : ℝ}
    (h : E.Rate b K ρ C) (t : ℕ) : (E.shift t).Rate b K ρ C :=
  fun _ n => (E.shift_cap t _ _ _ _ _ _).mpr (h _ n)

lemma epDig.Steps.shift {E : epDig A (d+1)} {S : epStep b d} {K : ℕ}
    (h : E.Steps S K) (t : ℕ) : (E.shift t).Steps S K := by
  refine ⟨fun _ => (E.shift_cap t _ _ _ _ _ _).mpr (h.1 _),?_⟩
  intro i j u hu
  rw [shift_project,shift_cap]
  exact h.2 _ j u hu

end EPProjWitness

section EPProjParam
open Finset
open scoped Classical
variable {b : ℕ}

lemma ep_small_factor {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t*b < a := by
  obtain ⟨t,ht,hu⟩ := exists_between (show 0 < min 1 (a / (|b|+1)) by positivity)
  have he := lt_min_iff.mp hu
  refine ⟨t,ht,he.1,?_⟩
  have hh := (lt_div_iff₀ (by positivity : 0 < |b|+1)).mp he.2
  exact (mul_le_mul_of_nonneg_left ((le_abs_self b).trans (by linarith)) ht.le).trans_lt hh

lemma epStep.exists_param (hb : 1 < b) (d R : ℕ) {s σ α : ℝ} (hs : s < σ)
    (ha : 0 < α) (G : ℝ) :
    ∃ ρ < s, ∀ C C' : ℝ, ∃ S : epStep b d,
      0 < S.gain R σ s G ∧ S.s ≤ ρ*S.k-C ∧
        S.s+S.gap-S.k * Real.log b ≤ (s-Real.log b + α)*S.k-C' := by
  let D := d+1
  obtain ⟨l,hl⟩ := ep_choose_ceil (sub_pos.mpr hs) (R * (Real.log 2 + D * Real.log 3 + 1))
  obtain ⟨δ,hd,hd',hdm⟩ := ep_small_factor zero_lt_one (epBrMax b D l)
  have he : 0 < l*(σ-s) - R * epBrThreshold b D l δ := by
    have hh := mul_le_mul_of_nonneg_left hdm.le (Nat.cast_nonneg (α:=ℝ) R)
    unfold epBrThreshold
    unfold epBrMax at hh
    linarith only [hl,hh]
  obtain ⟨x,hx,_,hxm⟩ := ep_small_factor ha (epBrMax b D l)
  obtain ⟨ε,hε,_,hεR⟩ := ep_small_factor (mul_pos hx he) R
  let ρ := s-ε
  refine ⟨ρ,by unfold ρ; linarith,?_⟩
  intro C C'
  let η := x*(l*(σ-s) - R*epBrThreshold b D l δ) - ε*R
  let ζ := α - x*epBrMax b D l
  have hη : 0 < η := sub_pos.mpr hεR
  have hζ : 0 < ζ := sub_pos.mpr hxm
  obtain ⟨k,hk⟩ := ep_choose_ceil (lt_min hη hζ)
    (max (R*(C+G)) (epGridError D d + 1 + C' - C))
  have hk₁ := (le_max_left _ _).trans_lt (hk.trans_le
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) k)))
  have hk₂ := (le_max_right _ _).trans_lt (hk.trans_le
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg (α:=ℝ) k)))
  obtain ⟨τ,hτ,_,hτe⟩ := ep_small_factor zero_lt_one (epGridLoss b D k)
  obtain ⟨r,hlr,hr⟩ := epBrNoise_small hb D l k hτ
  let γ := x*k
  let c := γ * epBrMax b D l / epBrInfo b D r δ
  have hγ : 0 ≤ γ := mul_nonneg hx.le (Nat.cast_nonneg _)
  have hb' := epBrInfo_pos (Nat.zero_lt_of_lt hb) D r hd
  have hcc : 0 ≤ c := div_nonneg (mul_nonneg hγ (epBrMax_nn b D l)) hb'.le
  have hcγ : γ*epBrMax b D l ≤ c*epBrInfo b D r δ :=
    le_of_eq (div_mul_cancel₀ _ hb'.ne').symm
  let S : epStep b d :=
    ⟨k,l,r,hlr,δ,τ,γ,c,ρ*k-C,hd.le,hd',hr,hγ,hcc,hcγ⟩
  refine ⟨S,?_,le_rfl,?_⟩
  · change 0 < γ*l*(σ-s) + R*(ρ*k-C-G-γ*epBrThreshold b D l δ-k*s)
    unfold γ ρ
    unfold η at hk₁
    linarith only [hk₁]
  · change ρ*k-C + (γ*epBrMax b D l + epGridError D d + τ * epGridLoss b D k) -
      k*Real.log b ≤ (s-Real.log b+α)*k-C'
    unfold γ ρ
    unfold ζ at hk₂
    linarith only [hk₂,hτe,mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) k)]

end EPProjParam

section EPProjBoost
open Finset Filter
open scoped Classical
variable {A : Type*} {D d b K R : ℕ}

def epUniformRate (X : Set (epDig A D)) (b K : ℕ) (ρ : ℝ) : Prop :=
  ∃ C ≥ 0, ∀ E ∈ X, E.Rate b K ρ C

def epFineRate (X : Set (epDig A D)) (b R : ℕ) (σ : ℝ) : Prop :=
  ∃ M L, ∀ E ∈ X, ∀ t, (E.shift t).Fine b R σ M L

lemma epDig.Rate.mono {E : epDig A D} {ρ C ρ' C' : ℝ} {K' : ℕ}
    (h : E.Rate b K ρ C) (hK : K' ≤ K) (hr : ρ' ≤ ρ) (hc : C ≤ C') :
    E.Rate b K' ρ' C' := by
  intro t n
  exact (h t n).mono (by gcongr)
    (sub_le_sub (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)) hc)

lemma epUniformRate.mono {X : Set (epDig A D)} {ρ ρ' : ℝ} {K' : ℕ}
    (h : epUniformRate X b K ρ) (hK : K' ≤ K) (hr : ρ' ≤ ρ) :
    epUniformRate X b K' ρ' := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun E he => (h E he).mono hK hr le_rfl⟩

lemma epUniformRate.baseline [Fintype A] [Nonempty A] {X : Set (epDig A D)}
    (b : ℕ) (hx : ∀ E ∈ X, E.Bounded K) :
    epUniformRate X b K (-(K + Real.log (Fintype.card A))) := by
  refine ⟨0,le_rfl,?_⟩
  intro E he t n
  exact (E.cap_baseline (hx E he) b t n n _).mono le_rfl (by linarith)

lemma epUniformRate.of_eventually [Fintype A] [Nonempty A] {X : Set (epDig A D)}
    {ρ : ℝ} (hx : ∀ E ∈ X, E.Bounded K)
    (h : ∀ᶠ n : ℕ in atTop, ∀ E ∈ X, ∀ t, (E.shift t).Cap b 0 n n (20*K) (ρ*n)) :
    epUniformRate X b K ρ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let C := (N:ℝ) * (|ρ| + (K + Real.log (Fintype.card A)))
  have hh : 0 ≤ |ρ| + (K + Real.log (Fintype.card A)) :=
    (add_nonneg) (abs_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hh
  refine ⟨C,hc,?_⟩
  intro E he t n
  by_cases hn : N ≤ n
  · have hh' := hN n hn E he t
    rw [epDig.shift_cap,Nat.add_zero] at hh'
    exact hh'.mono le_rfl (sub_le_self _ hc)
  refine (E.cap_baseline (hx E he) b t n n _).mono le_rfl ?_
  have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_ge hn) : (n:ℝ) ≤ N) hh
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (Nat.cast_nonneg (α:=ℝ) n)
  unfold C
  linarith only [h1,h2]

def epDetect [Fintype A] (X : Set (epDig A D)) (b K R : ℕ) (σ s a c : ℝ) : Prop :=
  ∀ C : ℝ, ∃ M : ℕ, ∃ H : ℝ, ∀ E ∈ X, ∀ u J : ℕ,
    ∀ (p : epLaw (Fin J → A)) (W : ℕ → (Fin J → A) → A), p.mass = 1 →
    (E.shift u).Valid p W J → (E.shift u).Focus b p W J K →
    ∀ ρ ≤ s, (E.shift u).Rate b K ρ C →
    ∀ n ≥ M, ∀ t, t+(n+R*n) ≤ J →
    (E.shift u).Cap b t n (n+R*n) 1 (σ*n) →
    a*n ≤ c * (E.shift u).bill p W ρ C K t n (R*n) + H

lemma epUniformRate.boost [Fintype A] [Nonempty A] {X : Set (epDig A D)}
    (hK : 1 ≤ K) (hb : 1 < b) (hx : ∀ E ∈ X, E.Bounded K)
    {σ s a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hs : ∀ ρ < s, epUniformRate X b K ρ)
    (hf : epFineRate X b R σ) (hd : epDetect X b K R σ s a c) :
    ∃ ρ > s, epUniformRate X b K ρ := by
  obtain ⟨δ,hδ,_,hδ'⟩ := ep_small_factor ha (c*8*((R+1:ℕ):ℝ))
  let ρ := s-δ/2
  have hρ : ρ < s := by unfold ρ; linarith
  obtain ⟨C,hC,hρC⟩ := hs ρ hρ
  obtain ⟨M,H,hM⟩ := hd C
  obtain ⟨m,L,hm⟩ := hf
  let γ := a - δ*(c*8*((R+1:ℕ):ℝ))
  obtain ⟨m₀,hm₀⟩ := ep_choose_ceil (show 0 < γ from sub_pos.mpr hδ') H
  let N := max m₀ (max M m)
  refine ⟨ρ+δ,by unfold ρ; linarith,epUniformRate.of_eventually hx ?_⟩
  filter_upwards [epDig.bill_eventually A D K b R ρ C σ hδ N L] with J hJ
  intro E he u
  by_contra hv'
  obtain ⟨p,W,hp,hv,hf',hz,hD⟩ := (E.shift u).witness hv'
  have hg : (E.shift u).Fine b R σ N L :=
    fun n hn => hm E he u n (by unfold N at hn; omega)
  obtain ⟨n,hn,t,ht,hcap,hbill⟩ := hJ (E.shift u) p W hp hK hb ((hx E he).shift u) hv hf'
    ((hρC E he).shift u) hC hz hD hg
  have hl := hM E he u J p W hp hv hf' ρ hρ.le ((hρC E he).shift u) n
    (by unfold N at hn; omega) t ht hcap
  have hu := mul_le_mul_of_nonneg_left hbill hc
  have hh := hm₀.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show m₀ ≤ n by unfold N at hn; omega)) (sub_nonneg.mpr hδ'.le))
  unfold γ at hh
  linarith only [hh,hu,hl]

end EPProjBoost

section EPProjSharp
open Finset
open scoped Classical
variable {A : Type*} [Fintype A] [Nonempty A] {D d b K R : ℕ}

lemma epUniformRate.of_improvement {X : Set (epDig A D)} (hx : ∀ E ∈ X, E.Bounded K)
    {T : ℝ} (h : ∀ s < T, (∀ ρ < s, epUniformRate X b K ρ) →
     ∃ ρ > s, epUniformRate X b K ρ) :
    ∀ ρ < T, epUniformRate X b K ρ := by
  intro ρ hρ
  by_contra hb
  let S := {r | epUniformRate X b K r}
  have hs : S.Nonempty := ⟨_,epUniformRate.baseline b hx⟩
  have hh (r : ℝ) (hr : r ∈ S) : r ≤ ρ := le_of_not_gt fun h' =>
    hb (epUniformRate.mono hr le_rfl h'.le)
  have he (r : ℝ) (hr : r < sSup S) : epUniformRate X b K r := by
    obtain ⟨t,ht,ht'⟩ := exists_lt_of_lt_csSup hs hr
    exact epUniformRate.mono ht le_rfl ht'.le
  obtain ⟨r,hr,hr'⟩ := h (sSup S) ((csSup_le hs hh).trans_lt hρ) he
  exact hr.not_ge (le_csSup ⟨ρ,hh⟩ (show r ∈ S from hr'))

lemma epUniformRate.zero {X : Set (epDig A 0)}
    (hK : 1 ≤ K) (hb : 1 < b) (hx : ∀ E ∈ X, E.Bounded K)
    {T : ℝ} (hf : ∀ σ < T, ∃ R : ℕ, 0 < R ∧ epFineRate X b R σ) :
    ∀ ρ < T, epUniformRate X b K ρ := by
  apply epUniformRate.of_improvement hx
  intro s hs hr
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hs
  obtain ⟨R,_,hf'⟩ := hf σ hσ'
  apply epUniformRate.boost hK hb hx (sub_pos.mpr hσ) zero_le_one hr hf'
  intro C
  refine ⟨0,epGeoCost 0 K,?_⟩
  intro E he u J p W hp hv hF ρ hρ hc n _ t ht hg
  have hh := (E.shift u).deficit_gap hp hK hb ((hx E he).shift u) hv hF hc ht hg
  have heq : epCell b (n+R*n) ∘ (E.shift u).image b W t n =
      epCell b n ∘ (E.shift u).image b W t n := by ext i j; exact Fin.elim0 j
  rw [heq] at hh
  unfold epDig.bill
  linarith only [hh,p.cut_nn W t n (R*n),mul_le_mul_of_nonneg_right hρ
    (Nat.cast_nonneg (α:=ℝ) n)]

def epAxesRate (X : Set (epDig A (d+1))) (b K : ℕ) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ E ∈ X, ∀ (j : Fin (d+1)) (u : epV (d+1)), ‖u‖ ≤ 1 →
    (E.project (epAxis j u)).Rate b K ρ C

lemma epUniformRate.succ {X : Set (epDig A (d+1))}
    (hK : 1 ≤ K) (hb : 1 < b) (hx : ∀ E ∈ X, E.Bounded K)
    {T : ℝ} (hf : ∀ σ < T, ∃ R : ℕ, 0 < R ∧ epFineRate X b R σ)
    (haxes : ∀ ρ < T-Real.log b, epAxesRate X b K ρ) :
    ∀ ρ < T, epUniformRate X b K ρ := by
  apply epUniformRate.of_improvement hx
  intro s hs hr
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hs
  obtain ⟨R,hR,hf'⟩ := hf σ hσ'
  let G := epGeoCost (d+1) K
  obtain ⟨C',hC'⟩ := haxes (s-Real.log b+(σ-s)) (by linarith only [hσ'])
  obtain ⟨ρ₀,hρ₀,hS⟩ := epStep.exists_param hb d R hσ (sub_pos.mpr hσ) G
  obtain ⟨C,_,hC⟩ := hr ρ₀ hρ₀
  obtain ⟨S,hg,h0,h1⟩ := hS C C'
  have hu (E : epDig A (d+1)) (he : E ∈ X) : E.Steps S K :=
    ⟨fun t => (hC E he t S.k).mono le_rfl h0,fun t j u hv =>
      (hC' E he j u hv t S.k).mono le_rfl h1⟩
  apply epUniformRate.boost hK hb hx hg S.inflation_nn hr hf'
  intro C₁
  refine ⟨S.k+S.r,S.startup G C₁ (epCostBound A K),?_⟩
  intro E he u J p W hp hv hF ρ hρ hc n hn t ht hcap
  have hk := hn.trans (Nat.le_mul_of_pos_left n hR)
  exact (mul_le_mul_of_nonneg_right (S.gain_ge R σ G hρ) (Nat.cast_nonneg _)).trans
    ((E.shift u).balance hp hK hb ((hx E he).shift u) hv hF hc ht
      ((hu E he).shift u) hk hcap)

end EPProjSharp

section EPProjSplit
open Finset
open scoped Classical
variable {A : Type*} {D d b K n m : ℕ}

def epFront (n m : ℕ) (x : Fin (n+m) → A) : Fin n → A := fun i => x (Fin.castAdd m i)
def epBack (n m : ℕ) (x : Fin (n+m) → A) : Fin m → A := fun i => x (Fin.natAdd n i)

lemma epFront_back {x y : Fin (n+m) → A} (h : epFront n m x = epFront n m y)
    (g : epBack n m x = epBack n m y) : x = y := by
  have he (z : Fin (n+m) → A) : Fin.append (epFront n m z) (epBack n m z) = z :=
    Fin.append_castAdd_natAdd
  exact (he x).symm.trans ((congrArg₂ Fin.append h g).trans (he y))

lemma epDig.prefix_width (E : epDig A D) (he : E.Bounded K) (hb : 1 < b) (hm : 0 < m)
    {t : ℕ} (x y : Fin (n+m) → A)
    (h : (b:ℝ)^(n+m) * ‖E.out b t x - E.out b t y‖ ≤ 20*K) :
    (b:ℝ)^n * ‖E.out b t (epFront n m x) - E.out b t (epFront n m y)‖ ≤ 14*K := by
  let X (z : Fin (n+m) → A) := E.out b t (epFront n m z)
  let Y (z : Fin (n+m) → A) := E.out b (t+n) (epBack n m z)
  let c := ((b:ℝ)^n)⁻¹
  have hh : ‖X x-X y‖ ≤ ‖E.out b t x-E.out b t y‖ + ‖c • (Y y-Y x)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [E.out_add,E.out_add,smul_sub]
    change ‖X x-X y‖ = ‖X x+c • Y x - (X y+c • Y y) + (c • Y y - c • Y x)‖
    congr 1
    abel
  have hr := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (b:ℝ)^n)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [mul_add,norm_smul,Real.norm_of_nonneg hc,← mul_assoc ((b:ℝ)^n) c,
    show (b:ℝ)^n*c=1 by unfold c; exact mul_inv_cancel₀ (by positivity),one_mul] at hr
  have hg : ‖Y y-Y x‖ ≤ 4*K := E.out_diff (by positivity) he hb _ _ _
  have hb' : (2:ℝ) ≤ (b:ℝ)^m := by
    exact_mod_cast (show 2 ≤ b^m from le_trans hb
      (by simpa using Nat.pow_le_pow_right (show 0 < b by omega) hm))
  have hs := mul_le_mul_of_nonneg_right hb'
    (by positivity : 0 ≤ (b:ℝ)^n * ‖E.out b t x-E.out b t y‖)
  rw [pow_add] at h
  change (b:ℝ)^n * ‖X x-X y‖ ≤ _
  linarith only [hr,hg,hs,h]

lemma epDig.cap_split (E : epDig A D) (he : E.Bounded K) (hb : 1 < b) (hm : 0 < m)
    {t : ℕ} {u v : ℝ} (hu : E.Cap b t n n (14*K) u)
    (hv : E.Cap b (t+n) m m (20*K) v) :
    E.Cap b t (n+m) (n+m) (20*K) (u+v) := by
  intro S hs
  let f := epFront (A:=A) n m
  let g := epBack (A:=A) n m
  have hh : E.Small b t n (14*K) (S.image f) := by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact E.prefix_width he hb hm i j (hs i hi j hj)
  have hg (x : Fin n → A) (_ : x ∈ S.image f) :
      ∑ i ∈ S.filter (fun i => f i = x), E.weight t i ≤ E.weight t x * Real.exp (-v) := by
    let T := S.filter fun i => f i = x
    have hT (i : Fin (n+m) → A) (hi : i ∈ T) := (mem_filter.mp hi).2
    have hs' : E.Small b (t+n) m (20*K) (T.image g) := by
      intro y hy z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      have ha := hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      rw [E.out_add,E.out_add] at ha
      change (b:ℝ)^(n+m) *
        ‖(E.out b t (f i) + ((b:ℝ)^n)⁻¹ • E.out b (t+n) (g i)) -
         (E.out b t (f j) + ((b:ℝ)^n)⁻¹ • E.out b (t+n) (g j))‖ ≤ _ at ha
      rw [hT i hi,hT j hj,ep_sm_scaled_sub (Nat.zero_lt_of_lt hb)] at ha
      exact ha
    have hg : Set.InjOn g ↑T :=
      fun i hi j hj e => epFront_back ((hT i hi).trans (hT j hj).symm) e
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hv _ hs') (E.weight_nn _ _))
    rw [sum_image hg,mul_sum]
    exact sum_congr rfl fun i hi => (E.weight_add t n m i).trans
      (congrArg (fun y => E.weight t y * E.weight (t+n) (g i)) (hT i hi))
  rw [← sum_fiberwise_of_maps_to (fun i => mem_image_of_mem f : ∀ i ∈ S, f i ∈ S.image f)]
  refine (sum_le_sum hg).trans ?_
  rw [← sum_mul,neg_add,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (hu _ hh) (Real.exp_pos _).le

noncomputable def epBlockCost (A : Type*) [Fintype A] (K n : ℕ) (ρ : ℝ) :=
  n * (|ρ| + (K + Real.log (Fintype.card A)))

lemma epBlockCost_nn (A : Type*) [Fintype A] (K n : ℕ) (ρ : ℝ) :
    0 ≤ epBlockCost A K n ρ :=
  mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (abs_nonneg _) (add_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))

lemma epDig.rate_block [Fintype A] [Nonempty A] (E : epDig A D) (he : E.Bounded K)
    (hb : 1 < b) (hn : 0 < n) {ρ : ℝ}
    (h : ∀ t, E.Cap b t n n (14*K) (ρ*n)) :
    E.Rate b K ρ (epBlockCost A K n ρ) := by
  intro t m
  induction m using Nat.strong_induction_on generalizing t with
  | ind m ih =>
    by_cases hm : m ≤ n
    · refine (E.cap_baseline he b t m m _).mono le_rfl ?_
      have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ) ≤ n)
        (add_nonneg (abs_nonneg ρ) (add_nonneg (Nat.cast_nonneg (α:=ℝ) K)
          (Real.log_natCast_nonneg (Fintype.card A))))
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self ρ) (Nat.cast_nonneg (α:=ℝ) m)
      unfold epBlockCost
      linarith only [h1,h2]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hm)
    exact (E.cap_split he hb (show 0 < l by omega) (h t)
      (ih l (by omega) (t+n))).mono le_rfl (by push_cast; linarith)

lemma epDig.project_cap_near (E : epDig A D) (he : E.Bounded K)
    (hb : 1 < b) {P Q : epV D →L[ℝ] epV d} {t : ℕ} {u : ℝ}
    (h : (E.project P).Cap b t n n (20*K) u)
    (hd : ‖P-Q‖ ≤ ((b:ℝ)^n)⁻¹) : (E.project Q).Cap b t n n (14*K) u := by
  intro S hs
  apply h
  intro x hx y hy
  have hh := hs x hx y hy
  rw [project_out,project_out,← map_sub] at hh ⊢
  let z := E.out b t x - E.out b t y
  have hz : ‖z‖ ≤ 4*K := E.out_diff (by positivity) he hb _ _ _
  have hg := (P-Q).le_opNorm z
  have hu := hg.trans (mul_le_mul hd hz (norm_nonneg _) (by positivity))
  have hl := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (b:ℝ)^n)
  rw [sub_apply,mul_inv_cancel_left₀ (by positivity : (b:ℝ)^n ≠ 0)] at hl
  have ha := norm_add_le (P z-Q z) (Q z)
  rw [sub_add_cancel] at ha
  have hm := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (b:ℝ)^n)
  change (b:ℝ)^n * ‖P z‖ ≤ _
  change (b:ℝ)^n * ‖Q z‖ ≤ _ at hh
  linarith only [hm,hl,hh]

end EPProjSplit

section EPProjCompact
open Finset Filter Metric
open scoped Classical Topology
variable {A : Type*} {D d e b K : ℕ}

def epProjected (X : Set (epDig A D)) (P : epV D →L[ℝ] epV d) :=
  (fun E : epDig A D => E.project P) '' X

lemma epProjected_mem {X : Set (epDig A D)} (P : epV D →L[ℝ] epV d)
    {E : epDig A D} (h : E ∈ X) : E.project P ∈ epProjected X P := ⟨E,h,rfl⟩

lemma epProjected_comp (X : Set (epDig A D)) (P : epV D →L[ℝ] epV d)
    (Q : epV d →L[ℝ] epV e) :
    epProjected (epProjected X P) Q = epProjected X (Q.comp P) := by
  rw [epProjected,epProjected,Set.image_image]
  rfl

lemma epProjected_id (X : Set (epDig A D)) :
    epProjected X (ContinuousLinearMap.id ℝ (epV D)) = X := by
  change (id : epDig A D → epDig A D) '' X = X
  exact Set.image_id X

lemma epProjected_bounded {X : Set (epDig A D)} (hx : ∀ E ∈ X, E.Bounded K)
    {P : epV D →L[ℝ] epV d} (hP : ‖P‖ ≤ 2) :
    ∀ E ∈ epProjected X P, E.Bounded ((2*K:ℕ):ℝ) := by
  rintro _ ⟨E,he,rfl⟩
  push_cast
  exact E.project_bounded P (hx E he) (by linarith [(Nat.cast_nonneg (α:=ℝ) K)])
    (mul_le_mul_of_nonneg_right hP (by positivity))

lemma ep_uniform_local {α : Type*} [TopologicalSpace α] {S : Set α} (hs : IsCompact S)
    (P : α → ℝ → Prop)
    (hm : ∀ x {u v}, u ≤ v → P x u → P x v)
    (h : ∀ x ∈ S, ∃ C : ℝ, ∀ᶠ y in 𝓝[S] x, P y C) : ∃ C : ℝ, ∀ x ∈ S, P x C := by
  refine hs.induction_on (p:=fun T => ∃ C : ℝ, ∀ x ∈ T, P x C)
    ⟨0,fun _ h => False.elim h⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C,hC⟩
    exact ⟨C,fun x hx => hC x (hst hx)⟩
  · rintro s t ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨max C D,?_⟩
    rintro x (hx | hx)
    · exact hm x (le_max_left _ _) (hC x hx)
    · exact hm x (le_max_right _ _) (hD x hx)
  · intro x hx
    obtain ⟨C,hC⟩ := h x hx
    exact ⟨{y | P y C}, hC,C,fun _ h => h⟩

variable [Fintype A] [Nonempty A]

lemma epUniformRate.project_near {X : Set (epDig A D)} (hx : ∀ E ∈ X, E.Bounded K)
    (hb : 1 < b) {P : epV D →L[ℝ] epV d} {ρ σ : ℝ}
    (h : epUniformRate (epProjected X P) b (2*K) σ) (hr : ρ < σ) :
    ∃ C : ℝ, ∃ r : ℝ, 0 < r ∧ ∀ Q : epV D →L[ℝ] epV d, ‖Q‖ ≤ 2 → dist Q P < r →
      ∀ E ∈ X, (E.project Q).Rate b K ρ C := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨n,hn⟩ := ep_choose_ceil (sub_pos.mpr hr) C
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.cast_zero,mul_zero] at hn; linarith)
  refine ⟨epBlockCost A (2*K) n ρ,((b:ℝ)^n)⁻¹,by positivity,?_⟩
  intro Q hQ hd E he
  rw [dist_comm,dist_eq_norm] at hd
  have he' : E.Bounded ((2*K:ℕ):ℝ) := by
    refine ⟨fun t a => (hx E he).1 t a |>.trans ?_,fun t a hh => ((hx E he).2 t a hh).trans ?_⟩
    all_goals push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) K)]
  refine epDig.Rate.mono ((E.project Q).rate_block
    (epProjected_bounded hx hQ _ (epProjected_mem Q he)) hb hn' ?_) (by omega) le_rfl le_rfl
  intro t
  exact (E.project_cap_near he' hb (h _ (epProjected_mem P he) t n) hd.le).mono le_rfl
    (by linarith)

lemma epAxesRate.of_projected {X : Set (epDig A (d+1))} (hx : ∀ E ∈ X, E.Bounded K)
    (hb : 1 < b) {ρ σ : ℝ} (hr : ρ < σ)
    (h : ∀ (P : epV (d+1) →L[ℝ] epV d), Function.Surjective P → ‖P‖ ≤ 2 →
      epUniformRate (epProjected X P) b (2*K) σ) : epAxesRate X b K ρ := by
  let S := ⋃ j : Fin (d+1), (epAxis j) '' closedBall (0 : epV (d+1)) 1
  have hs : IsCompact S := isCompact_iUnion fun j =>
    (isCompact_closedBall _ _).image (epAxis_continuous j)
  have he (P : epV (d+1) →L[ℝ] epV d) (hp : P ∈ S) : Function.Surjective P ∧ ‖P‖ ≤ 2 := by
    obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp hp
    exact ⟨epAxis_surj j u,epAxis_norm j (by simpa only [mem_closedBall,dist_zero_right] using hu)⟩
  let F (P : epV (d+1) →L[ℝ] epV d) (C : ℝ) := ∀ E ∈ X, (E.project P).Rate b K ρ C
  have hh (P : epV (d+1) →L[ℝ] epV d) (hp : P ∈ S) :
      ∃ C : ℝ, ∀ᶠ Q in 𝓝[S] P, F Q C := by
    obtain ⟨C,r,hr',hh⟩ := epUniformRate.project_near hx hb (h P (he P hp).1 (he P hp).2) hr
    refine ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds P hr')]
      with Q hQ hQ'
    exact hh Q (he Q hQ).2 hQ'
  obtain ⟨C,hC⟩ := ep_uniform_local hs F
    (fun P _ _ hle h1 E he' => (h1 E he').mono le_rfl le_rfl hle) hh
  exact ⟨C,fun E he' j u hu => hC _ (Set.mem_iUnion.mpr
    ⟨j,u,by simpa only [mem_closedBall,dist_zero_right] using hu,rfl⟩) E he'⟩

end EPProjCompact

section EPProjUniform
open Finset
open scoped Classical
variable {A : Type*} {D d b K : ℕ}

def epFineAll (X : Set (epDig A D)) (b : ℕ) (T : ℝ) : Prop :=
  ∀ d ≤ D, ∀ P : epV D →L[ℝ] epV d, Function.Surjective P →
  ∀ σ < T-(D-d:ℝ)*Real.log b, ∃ R : ℕ, 0 < R ∧ epFineRate (epProjected X P) b R σ

lemma epFineAll.id {X : Set (epDig A D)} {T : ℝ} (h : epFineAll X b T) :
    ∀ σ < T, ∃ R : ℕ, 0 < R ∧ epFineRate X b R σ := by
  have hh := h D le_rfl (ContinuousLinearMap.id ℝ (epV D)) (fun x => ⟨x,rfl⟩)
  simpa only [epProjected_id,sub_self,zero_mul,sub_zero] using hh

lemma epFineAll.project {X : Set (epDig A D)} {T : ℝ} (h : epFineAll X b T)
    {P : epV D →L[ℝ] epV d} (hd : d ≤ D) (hp : Function.Surjective P) :
    epFineAll (epProjected X P) b (T-(D-d:ℝ)*Real.log b) := by
  intro e he Q hq σ hs
  rw [epProjected_comp]
  exact h e (he.trans hd) (Q.comp P) (hq.comp hp) σ (by linarith only [hs])

lemma epUniformRate.of_fine [Fintype A] [Nonempty A] {X : Set (epDig A D)}
    (hK : 1 ≤ K) (hb : 1 < b) (hx : ∀ E ∈ X, E.Bounded K)
    {T : ℝ} (hf : epFineAll X b T) :
    ∀ ρ < T, epUniformRate X b K ρ := by
  induction D generalizing K T with
  | zero => exact epUniformRate.zero hK hb hx hf.id
  | succ d ih =>
    refine epUniformRate.succ hK hb hx hf.id ?_
    intro ρ hρ
    obtain ⟨σ,hσ,hσ'⟩ := exists_between hρ
    apply epAxesRate.of_projected hx hb hσ
    intro P hp hP
    exact ih (by omega : 1 ≤ 2*K) (epProjected_bounded hx hP)
      (hf.project (Nat.le_succ d) hp) σ (by push_cast; linarith only [hσ'])

end EPProjUniform

section EPPhaseGroup
open Filter Metric
open scoped Classical Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def epGroupSpace (H : AddSubgroup E) : Submodule ℝ E :=
  { carrier := {x | ∀ t : ℝ, t • x ∈ H}, add_mem' := by
      intro x y hx hy t
      rw [smul_add]
      exact H.add_mem (hx t) (hy t),
    zero_mem' := fun t => by simpa only [smul_zero] using H.zero_mem,
    smul_mem' := by
      intro a x hx t
      rw [smul_smul]
      exact hx _ }

lemma epGroupSpace_sub (H : AddSubgroup E) {x : E} (h : x ∈ epGroupSpace H) : x ∈ H := by
  simpa only [one_smul] using (show (1:ℝ) • x ∈ H from h 1)

lemma ep_floor_scale_tendsto {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (ht : Tendsto r atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun i => (⌊t / r i⌋:ℝ) * r i) atTop (𝓝 t) := by
  have hh : Tendsto (fun i => t - r i) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=t)).sub ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ ?_
  · intro i
    have hu := (div_lt_iff₀ (hr i)).mp (Int.lt_floor_add_one (t/r i))
    change t-r i ≤ (⌊t/r i⌋:ℝ)*r i
    linarith only [hu]
  · intro i
    exact (le_div_iff₀ (hr i)).mp (Int.floor_le _)

lemma epGroupSpace_limit (H : AddSubgroup E) (hc : IsClosed (H : Set E))
    {r : ℕ → ℝ} {x : ℕ → E} {u : E}
    (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop (𝓝 0))
    (hu : Tendsto x atTop (𝓝 u)) (h : ∀ i, r i • x i ∈ H) : u ∈ epGroupSpace H := by
  intro t
  apply hc.mem_of_tendsto ((ep_floor_scale_tendsto hr ht t).smul hu)
  exact Eventually.of_forall fun i => by
    rw [mul_smul,Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem (h i) _

variable [FiniteDimensional ℝ E]

lemma epGroupSpace_discrete (H : AddSubgroup E) (hc : IsClosed (H : Set E))
    (W : Submodule ℝ E) (hd : Disjoint (epGroupSpace H) W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ H, x ∈ W → ‖x‖ < ε → x = 0 := by
  by_contra! h
  have he (n : ℕ) := h (1/((n:ℝ)+1)) (by positivity)
  choose x hx hw hu hn using he
  let r (n : ℕ) := ‖x n‖
  have hr (n : ℕ) : 0 < r n := norm_pos_iff.mpr (hn n)
  have ht : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hr n).le) (fun n => (hu n).le)
  let y (n : ℕ) := (r n)⁻¹ • x n
  have hy (n : ℕ) : y n ∈ sphere (0:E) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
    exact inv_mul_cancel₀ (hr n).ne'
  obtain ⟨u,hu',f,hf,hl⟩ := (isCompact_sphere _ _).tendsto_subseq hy
  have hW : u ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto hl
    (Eventually.of_forall (fun n => W.smul_mem _ (hw (f n))))
  have hH := epGroupSpace_limit H hc (fun n => hr (f n)) (ht.comp hf.tendsto_atTop) hl
    (fun n => by
      change r (f n) • ((r (f n))⁻¹ • x (f n)) ∈ H
      rw [smul_smul,mul_inv_cancel₀ (hr _).ne',one_smul]
      exact hx _)
  have hh := Submodule.disjoint_def.mp hd u hH hW
  simp [hh] at hu'

lemma epGroupSpace_open (H : AddSubgroup E) (hc : IsClosed (H : Set E)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ H, ‖x‖ < ε → x ∈ epGroupSpace H := by
  obtain ⟨W,hw⟩ := (epGroupSpace H).exists_isCompl
  obtain ⟨ε,hε,he⟩ := epGroupSpace_discrete H hc W hw.disjoint
  let P := W.projection (epGroupSpace H) hw.symm
  have hp : Continuous P := P.continuous_of_finiteDimensional
  obtain ⟨δ,hδ,hl⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x:=0)) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx hn
  have hd : P x ∈ H := by
    have hy := epGroupSpace_sub H (Submodule.sub_projection_mem hw.symm x)
    exact (show P x = x - (x-P x) by abel) ▸ H.sub_mem hx hy
  have hu : ‖P x‖ < ε := by
    simpa only [map_zero,dist_zero_right] using hl (show dist x 0 < δ by rwa [dist_zero_right])
  exact (Submodule.projection_apply_eq_zero_iff hw.symm).mp
    (he (P x) hd (Submodule.projection_apply_mem hw.symm x) hu)

end EPPhaseGroup

section EPPhaseBasic
open Filter Metric
open scoped Classical Topology
variable {ι : Type*} {b : ℕ}

noncomputable def epSpeed (b : ℕ) := Real.log 2 / Real.log b
noncomputable def epIndex (b t : ℕ) := ⌊(t:ℝ) * epSpeed b⌋₊
noncomputable def epPhase (b t : ℕ) := (t:ℝ) * epSpeed b - epIndex b t

lemma ep_log_pos (hb : 1 < b) : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
lemma epSpeed_pos (hb : 1 < b) : 0 < epSpeed b :=
  div_pos (Real.log_pos (by norm_num)) (ep_log_pos hb)
lemma epSpeed_le (hb : 1 < b) : epSpeed b ≤ 1 :=
  (div_le_one (ep_log_pos hb)).mpr
    (Real.log_le_log (by norm_num) (by exact_mod_cast hb))
lemma epSpeed_mul (hb : 1 < b) : epSpeed b * Real.log b = Real.log 2 :=
  div_mul_cancel₀ _ (ep_log_pos hb).ne'

lemma epPhase_nn (hb : 1 < b) (t : ℕ) : 0 ≤ epPhase b t :=
  sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (epSpeed_pos hb).le))
lemma epPhase_lt (b t : ℕ) : epPhase b t < 1 := by
  rw [epPhase,sub_lt_iff_lt_add',epIndex]
  exact Nat.lt_floor_add_one _
lemma epPhase_mul (hb : 1 < b) (t : ℕ) :
    epPhase b t * Real.log b = t * Real.log 2 - epIndex b t * Real.log b := by
  rw [epPhase,sub_mul,mul_assoc,epSpeed_mul hb]
lemma epIndex_mono (hb : 1 < b) : Monotone (epIndex b) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (epSpeed_pos hb).le)
lemma epIndex_le (hb : 1 < b) (t : ℕ) : epIndex b t ≤ t := by
  simpa only [epIndex,Nat.floor_natCast] using Nat.floor_mono
    (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) t) (epSpeed_le hb))
lemma epIndex_succ (hb : 1 < b) (t : ℕ) : epIndex b (t+1) ≤ epIndex b t + 1 := by
  have hh : ((t+1:ℕ):ℝ)*epSpeed b ≤ t*epSpeed b+1 := by
    push_cast
    linarith only [epSpeed_le hb]
  simpa only [epIndex,Nat.floor_add_one (mul_nonneg (Nat.cast_nonneg _) (epSpeed_pos hb).le)]
    using Nat.floor_mono hh

def epOrbit (a : ι → ℝ) : AddSubgroup (ι → ℝ) :=
  { carrier := {x | ∃ m : ℤ, ∃ z : ι → ℤ, ∀ i, x i = m * a i - z i}, add_mem' := by
      rintro x y ⟨m,z,h⟩ ⟨n,w,g⟩
      refine ⟨m+n,z+w,?_⟩
      intro i
      rw [Pi.add_apply,Pi.add_apply,h,g,Int.cast_add,Int.cast_add]
      ring,
    zero_mem' := ⟨0,0,by simp⟩,
    neg_mem' := by
      rintro x ⟨m,z,h⟩
      refine ⟨-m,-z,?_⟩
      intro i
      rw [Pi.neg_apply,Pi.neg_apply,h,Int.cast_neg,Int.cast_neg]
      ring }

noncomputable def epPhases (b : ι → ℕ) (t : ℕ) : ι → ℝ := fun i => epPhase (b i) t

lemma epPhases_mem (b : ι → ℕ) (t : ℕ) :
    epPhases b t ∈ epOrbit (epSpeed ∘ b) := by
  exact ⟨t,fun i => epIndex (b i) t,fun i => by simp [epPhases,epPhase]⟩

lemma epIndependentRadices.log_ne {b : ι → ℕ} (h : epIndependentRadices b)
    {i j : ι} (hij : i ≠ j) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    m * Real.log (b i) ≠ n * Real.log (b j) := by
  intro hh
  have hi := h.1 i
  have hj := h.1 j
  rw [← Real.log_pow,← Real.log_pow] at hh
  have he := Real.log_injOn_pos (show (b i:ℝ)^m ∈ Set.Ioi (0:ℝ) by exact pow_pos (by positivity : 0 < (b i:ℝ)) m)
    (show (b j:ℝ)^n ∈ Set.Ioi (0:ℝ) by exact pow_pos (by positivity : 0 < (b j:ℝ)) n) hh
  exact h.2 i j hij m n hm hn (by exact_mod_cast he)

variable [Fintype ι]

lemma epPhases_norm {b : ι → ℕ} (h : ∀ i, 1 < b i) (t : ℕ) : ‖epPhases b t‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simpa only [epPhases,Real.norm_of_nonneg (epPhase_nn (h i) t)] using (epPhase_lt (b i) t).le

lemma epPhases_close {b : ι → ℕ} (h : ∀ i, 1 < b i) {ε : ℝ} (he : 0 < ε) :
    ∃ s t : ℕ, ‖epPhases b t - epPhases b s‖ < ε ∧
      ∀ i, epIndex (b i) s < epIndex (b i) t := by
  have hh : ∀ t : ℕ, epPhases b t ∈ closedBall (0 : ι → ℝ) 1 :=
    fun t => by simpa only [mem_closedBall,dist_zero_right] using epPhases_norm h t
  obtain ⟨u,_,f,hf,hu⟩ := (isCompact_closedBall _ _).tendsto_subseq hh
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hu (ε/2) (by positivity)
  have he' : ∀ᶠ n : ℕ in atTop, ∀ i, epIndex (b i) (f N) < epIndex (b i) (f n) := by
    rw [eventually_all]
    intro i
    have hg : Tendsto (fun n => (f n:ℝ) * epSpeed (b i)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hf.tendsto_atTop).atTop_mul_const (epSpeed_pos (h i))
    filter_upwards [hg.eventually (eventually_ge_atTop ((epIndex (b i) (f N) + 1:ℕ):ℝ))]
      with n hn
    exact Nat.le_floor hn
  obtain ⟨n,hn,hi⟩ := ((eventually_ge_atTop N).and he').exists
  refine ⟨f N,f n,?_,hi⟩
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ u).trans_lt (by
    change dist ((epPhases b ∘ f) n) u + dist ((epPhases b ∘ f) N) u < ε
    linarith only [hN n hn,hN N le_rfl])

end EPPhaseBasic

section EPPhaseWave
open Filter Metric
open scoped Classical Topology
variable {ι : Type*} {b : ι → ℕ} {u : ι → ℝ} {M : ℝ}

def epSpread (b : ι → ℕ) (u : ι → ℝ) (M : ℝ) : Prop :=
  (∀ i, |u i| < 1) ∧ (∀ i, |u i * Real.log (b i)| < M) ∧
  ∀ i j, i ≠ j → 1/M < |u i * Real.log (b i) - u j * Real.log (b j)|

lemma epSpread.neg (h : epSpread b u M) : epSpread b (-u) M := by
  refine ⟨fun i => ?_,fun i => ?_,fun i j hij => ?_⟩
  · simpa only [Pi.neg_apply,abs_neg] using h.1 i
  · simpa only [Pi.neg_apply,neg_mul,abs_neg] using h.2.1 i
  · simpa only [Pi.neg_apply,neg_mul,neg_sub_neg,abs_sub_comm] using h.2.2 i j hij

variable [Fintype ι]

lemma epSpread.eventually (h : epSpread b u M) :
    ∀ᶠ v in 𝓝 u, epSpread b v M := by
  unfold epSpread
  rw [eventually_and,eventually_and,eventually_all,eventually_all,eventually_all]
  refine ⟨?_,?_,?_⟩
  · intro i
    exact (show Continuous (fun v : ι → ℝ => |v i|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (h.1 i))
  · intro i
    exact (show Continuous (fun v : ι → ℝ => |v i * Real.log (b i)|) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (h.2.1 i))
  · intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ g => (g hij).elim
    have hc : Continuous (fun v : ι → ℝ => |v i * Real.log (b i) - v j * Real.log (b j)|) :=
      by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (h.2.2 i j hij))).mono
      (fun _ h' _ => h')

lemma epSpread.of_injective (hu : ‖u‖ < 1)
    (hi : Function.Injective (fun i => u i * Real.log (b i))) :
    ∃ M : ℝ, 1 < M ∧ epSpread b u M := by
  have ht : ∀ᶠ M : ℝ in atTop, ∀ i, |u i * Real.log (b i)| < M :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  have hs : ∀ᶠ M : ℝ in atTop, ∀ i j, i ≠ j →
      1/M < |u i * Real.log (b i) - u j * Real.log (b j)| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ g => (g hij).elim
    have hh : 0 < |u i * Real.log (b i) - u j * Real.log (b j)| :=
      abs_pos.mpr (sub_ne_zero.mpr (hi.ne hij))
    exact (tendsto_inv_atTop_zero.eventually (gt_mem_nhds hh)).mono
      (fun _ h _ => by rwa [one_div])
  obtain ⟨M,hM,h1,h2⟩ := ((eventually_gt_atTop (1:ℝ)).and (ht.and hs)).exists
  exact ⟨M,hM,fun i => (norm_le_pi_norm u i).trans_lt hu,h1,h2⟩

lemma epPhases_spread (hb : epIndependentRadices b) :
    ∃ (M : ℝ) (u : ι → ℝ), 1 < M ∧ epSpread b u M ∧
      u ∈ epGroupSpace (epOrbit (epSpeed ∘ b)).topologicalClosure := by
  let H := epOrbit (epSpeed ∘ b)
  obtain ⟨ε,hε,he⟩ := epGroupSpace_open H.topologicalClosure H.isClosed_topologicalClosure
  obtain ⟨s,t,ht,hi⟩ := epPhases_close hb.1 (lt_min hε zero_lt_one)
  let u := epPhases b t - epPhases b s
  have hh : u ∈ H.topologicalClosure :=
    subset_closure (H.sub_mem (epPhases_mem b t) (epPhases_mem b s))
  have hg : Function.Injective (fun i => u i * Real.log (b i)) := by
    intro i j h
    by_contra hij
    apply hb.log_ne hij (Nat.sub_pos_of_lt (hi i)) (Nat.sub_pos_of_lt (hi j))
    simp only [u,Pi.sub_apply,epPhases,sub_mul,epPhase_mul (hb.1 i),epPhase_mul (hb.1 j)] at h
    rw [Nat.cast_sub (hi i).le,Nat.cast_sub (hi j).le]
    linarith only [h]
  obtain ⟨M,hM,hu⟩ := epSpread.of_injective (lt_min_iff.mp ht).2 hg
  exact ⟨M,u,hM,hu,he u hh (lt_min_iff.mp ht).1⟩

noncomputable def epWave (b : ι → ℕ) (N h : ℕ) (z : ι → ℤ) (i : ι) :=
  (N:ℝ) * (h * epSpeed (b i) - z i)

lemma epPhases_wave (hb : epIndependentRadices b) :
    ∃ M : ℝ, 1 < M ∧ ∀ N : ℕ, 0 < N → ∃ h : ℕ, ∃ z : ι → ℤ,
      epSpread b (epWave b N h z) M := by
  obtain ⟨M,u,hM,hu,h⟩ := epPhases_spread hb
  refine ⟨M,hM,?_⟩
  intro N hN
  let a := ((N:ℝ)⁻¹) • u
  let H := epOrbit (epSpeed ∘ b)
  have ha : a ∈ closure (H : Set (ι → ℝ)) := h ((N:ℝ)⁻¹)
  have hc : Tendsto (fun v : ι → ℝ => (N:ℝ) • v) (𝓝 a) (𝓝 u) := by
    have hh := (show Continuous (fun v : ι → ℝ => (N:ℝ) • v) by fun_prop).tendsto a
    simpa only [a,smul_smul,mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0),one_smul] using hh
  have hg : {v | epSpread b ((N:ℝ) • v) M} ∈ 𝓝 a := hc.eventually hu.eventually
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp ha _ hg
  obtain ⟨m,z,hz⟩ := hv'
  rcases le_total 0 m with hm|hm
  · refine ⟨m.toNat,z,?_⟩
    have he : epWave b N m.toNat z = (N:ℝ) • v := by
      ext i
      simp only [epWave,Pi.smul_apply,smul_eq_mul,hz,Function.comp_apply]
      rw [← Int.cast_natCast m.toNat,Int.toNat_of_nonneg hm]
    rw [he]
    exact hv
  · refine ⟨(-m).toNat,-z,?_⟩
    have he : epWave b N (-m).toNat (-z) = -((N:ℝ) • v) := by
      ext i
      simp only [epWave,Pi.smul_apply,smul_eq_mul,hz,Function.comp_apply,Pi.neg_apply]
      rw [← Int.cast_natCast (-m).toNat,Int.toNat_of_nonneg (neg_nonneg.mpr hm),
        Int.cast_neg,Int.cast_neg]
      ring
    rw [he]
    exact epSpread.neg hv

end EPPhaseWave

section EPExpSlope
open Finset
open scoped Classical
variable {ι : Type*}

noncomputable def epExSum (S : Finset ι) (c a : ι → ℝ) (t : ℝ) :=
  ∑ i ∈ S, c i * Real.exp (a i * t)

lemma epExSum_sub (S : Finset ι) (c a : ι → ℝ) (b t : ℝ) :
    epExSum S c (fun i => a i - b) t = epExSum S c a t * Real.exp (-b*t) := by
  rw [epExSum,epExSum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,← Real.exp_add,sub_mul,neg_mul,sub_eq_add_neg]

lemma epExSum_deriv (S : Finset ι) (c a : ι → ℝ) (x : ℝ) :
    HasDerivAt (epExSum S c a) (epExSum S (fun i => c i * a i) a x) x := by
  apply HasDerivAt.fun_sum (A:=fun i y => c i * Real.exp (a i * y))
  intro i _
  convert (((hasDerivAt_id' x).const_mul (a i)).exp.const_mul (c i)) using 1
  ring

lemma epExSum_bound {M u x : ℝ} (hu : |u| ≤ M) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Real.exp (u*x) ≤ Real.exp M := by
  apply Real.exp_le_exp.mpr
  have hh : |u*x| ≤ M := by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans hu
  exact le_of_abs_le hh

lemma epExSum_pair {S : Finset ι} {c a : ι → ℝ} {M ε N x y : ℝ}
    (hN : 0 < N) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hxy : 1 ≤ N*(y-x)) {k : ι} (hk : k ∈ S) (ha : |a k| ≤ M)
    (h1 : |epExSum S c a x| ≤ ε) (h2 : |epExSum S c a y| ≤ ε) :
    ∃ z ∈ Set.Ioo x y,
    |epExSum (S.erase k) (fun i => c i * (a i-a k)) a z| ≤
      ε * (2 * Real.exp M * Real.exp M * N) := by
  let f := epExSum S c (fun i => a i-a k)
  let d := fun i => c i * (a i-a k)
  let g := epExSum S d (fun i => a i-a k)
  have hd (t : ℝ) : HasDerivAt f (g t) t := epExSum_deriv _ _ _ _
  have hx' : x < y := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.mpr h)]
  obtain ⟨z,hz,hg⟩ := exists_hasDerivAt_eq_slope f g hx'
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    (fun x _ => hd x)
  refine ⟨z,hz,?_⟩
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hf : |epExSum S c a t| ≤ ε) :
      |f t| ≤ ε * Real.exp M := by
    rw [show f t = _ from epExSum_sub S c a (a k) t,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hf (epExSum_bound (by simpa only [abs_neg] using ha : |-a k| ≤ M) ht)
      (Real.exp_pos _).le ((abs_nonneg _).trans hf)
  have hv : |g z| ≤ 2*(ε*Real.exp M)*N := by
    rw [hg,abs_div,abs_of_pos (sub_pos.mpr hx'),div_le_iff₀ (sub_pos.mpr hx'),mul_assoc]
    have hn := (abs_nonneg _).trans h1
    exact (abs_sub _ _).trans ((add_le_add (he y hy h2) (he x hx h1)).trans
      ((two_mul _).symm.le.trans (le_mul_of_one_le_right (by positivity) hxy)))
  have heq : epExSum (S.erase k) d a z = g z * Real.exp (a k*z) := by
    rw [show g z = _ from epExSum_sub S d a (a k) z,mul_assoc,← Real.exp_add,neg_mul,
      neg_add_cancel,Real.exp_zero,mul_one]
    rw [epExSum,epExSum,← add_sum_erase S (fun i => d i * Real.exp (a i*z)) hk]
    simp [d]
  rw [heq,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul hv (epExSum_bound ha ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩)
    (Real.exp_pos _).le ((abs_nonneg _).trans hv)).trans_eq (by ring)

end EPExpSlope

section EPExpLevel
open Finset
open scoped Classical
variable {ι : Type*}

noncomputable def epExCost (M : ℝ) :=
  Real.exp M + 1 + M * (2 * Real.exp M * Real.exp M)

lemma epExCost_ge {M : ℝ} (hM : 0 < M) : 1 ≤ epExCost M := by
  unfold epExCost
  exact (le_add_of_nonneg_left (Real.exp_pos M).le).trans (le_add_of_nonneg_right (by positivity))

lemma epExSum_small {a c : ι → ℝ} {M ε N : ℝ} (hM : 0 < M) (hN : 1 ≤ N)
    (ha : ∀ i, |a i| ≤ M) (hg : ∀ i j, i ≠ j → 1/M ≤ |a i-a j|)
    {S : Finset ι} {i : ι} (hi : i ∈ S) {d : ℕ} (hS : S.card ≤ d)
    (x : ℕ → ℝ)
    (hx : ∀ j < 2^d, x j ∈ Set.Icc (0:ℝ) 1)
    (hs : ∀ j k, j < k → k < 2^d → 1 ≤ N*(x k-x j))
    (hv : ∀ j < 2^d, |epExSum S c a (x j)| ≤ ε) :
    |c i| ≤ ε * (epExCost M*N)^d := by
  induction d generalizing S c x ε with
  | zero => exact (not_lt.mpr hS (card_pos.mpr ⟨i,hi⟩)).elim
  | succ d ih =>
    have hε := (abs_nonneg _).trans (hv 0 (by positivity))
    by_cases h : ∀ k ∈ S, k = i
    · have hOne : S = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,h⟩
      have hh := hv 0 (by positivity)
      rw [hOne,epExSum,sum_singleton] at hh
      have hq := epExSum_bound (show |-a i| ≤ M by simpa using ha i) (hx 0 (by positivity))
      have hu := mul_le_mul hh hq (Real.exp_pos _).le hε
      rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_assoc,← Real.exp_add,neg_mul,
        (add_neg_cancel),Real.exp_zero,mul_one] at hu
      refine hu.trans (mul_le_mul_of_nonneg_left ?_ hε)
      have hh' : Real.exp M ≤ epExCost M := by
        unfold epExCost
        exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right (by positivity))
      have hc := epExCost_ge hM
      have h1 := le_mul_of_one_le_right (zero_le_one.trans hc) hN
      exact (hh'.trans h1).trans (le_self_pow₀ (hc.trans h1) (by omega))
    push Not at h
    obtain ⟨k,hk,hki⟩ := h
    let c' := fun i => c i * (a i-a k)
    let ε' := ε * (2*Real.exp M*Real.exp M*N)
    have hpair (j : ℕ) (hj : j < 2^d) :
        ∃ z ∈ Set.Ioo (x (2*j)) (x (2*j+1)), |epExSum (S.erase k) c' a z| ≤ ε' := by
      have ht : 2*j+1 < 2^(d+1) := by rw [pow_succ]; omega
      exact epExSum_pair (zero_lt_one.trans_le hN) (hx (2*j) (by omega)) (hx _ ht)
        (hs _ _ (by omega) ht) hk (ha k) (hv _ (by omega)) (hv _ ht)
    choose z hz hu using hpair
    let y (j : ℕ) := if hj : j < 2^d then z j hj else 0
    have hy (j : ℕ) (hj : j < 2^d) : y j ∈ Set.Ioo (x (2*j)) (x (2*j+1)) := by
      unfold y
      rw [dite_eq_left hj]
      exact hz j hj
    have hy₁ (j : ℕ) (hj : j < 2^d) : y j ∈ Set.Icc (0:ℝ) 1 := by
      have ht : 2*j+1 < 2^(d+1) := by rw [pow_succ]; omega
      exact ⟨(hx (2*j) (by omega)).1.trans (hy j hj).1.le,
        (hy j hj).2.le.trans (hx _ ht).2⟩
    have hy₂ (j l : ℕ) (hj : j < l) (hl : l < 2^d) : 1 ≤ N * (y l-y j) := by
      have ht : 2*l < 2^(d+1) := by rw [pow_succ]; omega
      exact (hs (2*j+1) (2*l) (by omega) ht).trans (mul_le_mul_of_nonneg_left
        (sub_le_sub (hy l hl).1.le (hy j (hj.trans hl)).2.le) (zero_le_one.trans hN))
    have hy₃ (j : ℕ) (hj : j < 2^d) : |epExSum (S.erase k) c' a (y j)| ≤ ε' := by
      unfold y
      rw [dite_eq_left hj]
      exact hu j hj
    have hi' : i ∈ S.erase k := mem_erase.mpr ⟨hki.symm,hi⟩
    have hS' : (S.erase k).card ≤ d := by rw [card_erase_of_mem hk]; omega
    have hh := ih hi' hS' y hy₁ hy₂ hy₃
    have hl := mul_le_mul_of_nonneg_left (hg _ _ hki.symm) (abs_nonneg (c i))
    rw [← abs_mul] at hl
    have ht := mul_le_mul_of_nonneg_left (hl.trans hh) hM.le
    rw [← mul_assoc,mul_comm M, mul_assoc, mul_one_div_cancel hM.ne', mul_one] at ht
    rw [pow_succ]
    have hn := zero_le_one.trans hN
    have he : M*(2*Real.exp M*Real.exp M) ≤ epExCost M :=
      le_add_of_nonneg_left (by positivity)
    have hc := epExCost_ge hM
    have hm := mul_le_mul_of_nonneg_left he
      (show 0 ≤ ε*(epExCost M*N)^d*N by positivity)
    unfold ε' at ht
    linarith only [ht,hm]

end EPExpLevel

section EPExpPoints
open Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {D : ℕ}

lemma epExSum_points {a c : ι → ℝ} {M ε : ℝ} {N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (ha : ∀ i, |a i| ≤ M) (hg : ∀ i j, i ≠ j → 1/M ≤ |a i-a j|)
    (U : Finset ℕ) (hu : U ⊆ range N)
    (hv : ∀ j ∈ U, |epExSum univ c a (j/N:ℝ)| ≤ ε)
    (hc : 2^Fintype.card ι ≤ U.card) (i : ι) :
    |c i| ≤ ε * (epExCost M*N)^Fintype.card ι := by
  let f := U.orderEmbOfFin rfl
  let x (j : ℕ) := if hj : j < U.card then (f ⟨j,hj⟩:ℝ)/N else 0
  have hn : (0:ℝ) < N := by positivity
  refine epExSum_small hM (by exact_mod_cast hN : (1:ℝ) ≤ N) ha hg
    (mem_univ i) (le_of_eq card_univ) x ?_ ?_ ?_
  · intro j hj
    have hj' := hj.trans_le hc
    have hh := mem_range.mp (hu (U.orderEmbOfFin_mem rfl ⟨j,hj'⟩))
    unfold x
    rw [dite_eq_left hj']
    exact ⟨by positivity,(div_le_one hn).mpr (Nat.cast_le.mpr hh.le)⟩
  · intro j k h hk
    have hk' := hk.trans_le hc
    have hj' := h.trans hk'
    have hh := f.strictMono (show (⟨j,hj'⟩:Fin U.card) < ⟨k,hk'⟩ from h)
    unfold x
    rw [dite_eq_left hj',dite_eq_left hk',← sub_div,mul_div_cancel₀ _ hn.ne']
    rw [le_sub_iff_add_le',← Nat.cast_one,← Nat.cast_add]
    exact Nat.cast_le.mpr hh
  · intro j hj
    unfold x
    rw [dite_eq_left (hj.trans_le hc)]
    exact hv _ (U.orderEmbOfFin_mem rfl _)

noncomputable def epExVec (c : ι → epV D) (a : ι → ℝ) (t : ℝ) : epV D :=
  ∑ i, Real.exp (a i*t) • c i

lemma epExVec_points {a : ι → ℝ} {c : ι → epV D} {M ε : ℝ} {N : ℕ}
    (hM : 0 < M) (he : 0 ≤ ε) (hN : 0 < N)
    (ha : ∀ i, |a i| ≤ M) (hg : ∀ i j, i ≠ j → 1/M ≤ |a i-a j|)
    (U : Finset ℕ) (hu : U ⊆ range N)
    (hv : ∀ j ∈ U, ‖epExVec c a (j/N:ℝ)‖ ≤ ε)
    (hc : 2^Fintype.card ι ≤ U.card) (i : ι) :
    ‖c i‖ ≤ ε * (epExCost M*N)^Fintype.card ι := by
  have hm := epExCost_ge hM
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro l
  apply epExSum_points (c:=fun j => c j l) hM hN ha hg U hu _ hc i
  intro j hj
  have hh := (norm_le_pi_norm (epExVec c a (j/N:ℝ)) l).trans (hv j hj)
  simpa only [Real.norm_eq_abs,epExVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,epExSum,mul_comm]
    using hh

end EPExpPoints

section EPPhaseWrap
open Finset
open scoped Classical
variable {ι : Type*} {b : ι → ℕ} {D N h t s : ℕ} {z : ι → ℤ} {M : ℝ}

noncomputable def epWrap (b : ι → ℕ) (t h : ℕ) (z : ι → ℤ) (s : ℕ) (i : ι) : ℤ :=
  (epIndex (b i) (t+s*h):ℤ) - epIndex (b i) t - s*z i

lemma epWave_phase (hN : 0 < N) (t s : ℕ) (i : ι) :
    epPhase (b i) (t+s*h) =
    epPhase (b i) t - epWrap b t h z s i + epWave b N h z i * ((s:ℝ)/N) := by
  unfold epPhase epWrap epWave
  push_cast
  field_simp
  ring

lemma epWrap_bounds (hb : ∀ i, 1 < b i) (hd : epSpread b (epWave b N h z) M)
    (t : ℕ) (hs : s < N) (i : ι) :
    -1 ≤ epWrap b t h z s i ∧ epWrap b t h z s i ≤ 1 := by
  have hN : 0 < N := by omega
  have hh : |epWave b N h z i * ((s:ℝ)/N)| < 1 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)/N)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr hs.le))).trans_lt (hd.1 i)
  have he := epWave_phase (b:=b) (h:=h) (z:=z) hN t s i
  have ht := epPhase_nn (hb i) t
  have ht' := epPhase_lt (b i) t
  have hu := epPhase_nn (hb i) (t+s*h)
  have hu' := epPhase_lt (b i) (t+s*h)
  have hl : (-2:ℝ) < epWrap b t h z s i := by
    linarith only [he,ht,hu',(abs_lt.mp hh).1]
  have hr : (epWrap b t h z s i:ℝ) < 2 := by
    linarith only [he,ht',hu,(abs_lt.mp hh).2]
  have hl' : -2 < epWrap b t h z s i := by exact_mod_cast hl
  have hr' : epWrap b t h z s i < 2 := by exact_mod_cast hr
  omega

variable [Fintype ι]

noncomputable def epWraps (ι : Type*) [Fintype ι] : Finset (ι → ℤ) :=
  Finset.Icc (fun _ => -1) (fun _ => 1)

lemma epWrap_mem (hb : ∀ i, 1 < b i) (hd : epSpread b (epWave b N h z) M)
    (t : ℕ) (hs : s < N) : epWrap b t h z s ∈ epWraps ι :=
  mem_Icc.mpr ⟨fun i => (epWrap_bounds hb hd t hs i).1,fun i => (epWrap_bounds hb hd t hs i).2⟩

noncomputable def epMix (b : ι → ℕ) (x : ι → epV D) (t : ℕ) : epV D :=
  ∑ i, Real.exp (epPhase (b i) t * Real.log (b i)) • x i

noncomputable def epMixCoeff (b : ι → ℕ) (x : ι → epV D) (t : ℕ) (w : ι → ℤ) (i : ι) :=
  Real.exp ((epPhase (b i) t - w i) * Real.log (b i)) • x i

noncomputable def epSlope (b : ι → ℕ) (N h : ℕ) (z : ι → ℤ) (i : ι) :=
  epWave b N h z i * Real.log (b i)

lemma epMix_eq (hN : 0 < N) (b : ι → ℕ) (x : ι → epV D) (h t s : ℕ) (z : ι → ℤ) :
    epMix b x (t+s*h) =
      epExVec (epMixCoeff b x t (epWrap b t h z s)) (epSlope b N h z) ((s:ℝ)/N) := by
  apply sum_congr rfl
  intro i _
  rw [epMixCoeff,epSlope,smul_smul,← Real.exp_add,epWave_phase (b:=b) (h:=h) (z:=z) hN t s i]
  congr 2
  ring

lemma epMixCoeff_bound (hb : ∀ i, 1 < b i) (x : ι → epV D) (t : ℕ)
    {w : ι → ℤ} (hw : w ∈ epWraps ι) (i : ι) :
    ‖x i‖ ≤ b i * ‖epMixCoeff b x t w i‖ := by
  have ha := hb i
  have hu : (w i:ℝ) ≤ 1 := by exact_mod_cast (show w i ≤ 1 from (mem_Icc.mp hw).2 i)
  have he : 1 ≤ (b i:ℝ) * Real.exp ((epPhase (b i) t - w i)*Real.log (b i)) := by
    calc
      _ = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (Real.log (b i)+(epPhase (b i) t - w i)*Real.log (b i)) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_nonneg (show 0 ≤ 1+epPhase (b i) t-w i by
          linarith [epPhase_nn ha t]) (ep_log_pos ha).le
        linarith only [h1]
      _ = _ := by rw [Real.exp_add,Real.exp_log (by positivity)]
  rw [epMixCoeff,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) he

end EPPhaseWrap
