import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part019

section
open Filter Finset
open scoped BigOperators Classical

noncomputable def sqMJumpBase (α : ℝ) (t : ℕ) := ⌈(t:ℝ)^(9/10-α/2000)⌉₊
noncomputable def sqMJumpTop (α : ℝ) (t : ℕ) := ⌊(t:ℝ)^(1-α/1000)⌋₊

structure sqMJumpScale (α D : ℝ) (t : ℕ) : Prop where
  pos : 0 < sqMJumpBase α t
  order : sqMJumpBase α t ≤ sqMJumpTop α t
  top : sqMJumpTop α t ≤ t
  jump : ∀ j, Real.log (sqMJump (sqMJumpBase α t) (sqMJumpTop α t) j) ≤
    (t:ℝ)^(9/10-α/3000)/D
  total : ∀ j, Real.log (sqMSteps (sqMJumpBase α t) (sqMJumpTop α t) j) ≤
    j*((t:ℝ)^(9/10-α/3000)/D)

variable {α D : ℝ}

lemma sqMJumpBase_square (hα : α ≤ 1) {t : ℕ} (ht : 1 ≤ t) :
    (t:ℝ)^(17/10:ℝ) ≤ (sqMJumpBase α t:ℝ)^2 := by
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht
  refine le_trans (b := ((t:ℝ)^(9/10-α/2000))^2) ?_
    (pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _)
  rw [←Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num; linarith)

theorem sqMJumpEventually (ha : 0 < α) (hα : α ≤ 1) (hD : 0 < D) :
    ∀ᶠ t : ℕ in atTop, sqMJumpScale α D t := by
  filter_upwards [SqMdPower_const (by linarith : 9/10-α/2000 < 1-α/1000) 3,
    SqMdPower_compare (by linarith : 9/10-α/2000 < 9/10-α/3000) (14*D) 2,
    SqMdLog_eventually 1, eventually_ge_atTop (1:ℕ)] with t h₁ h₂ hl ht
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  let B := sqMJumpBase α t
  let H := sqMJumpTop α t
  have ho : (1:ℝ) ≤ (t:ℝ)^(9/10-α/2000) := Real.one_le_rpow ht' (by linarith)
  have hlo : (t:ℝ)^(9/10-α/2000) ≤ B := Nat.le_ceil _
  have hhi : (B:ℝ) < (t:ℝ)^(9/10-α/2000)+1 := Nat.ceil_lt_add_one (by positivity)
  have htop : (H:ℝ) ≤ (t:ℝ)^(1-α/1000) := Nat.floor_le (by positivity)
  have hB : 0 < B := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hlo)
  have hBH : B+1 ≤ H := by apply Nat.le_floor; push_cast; linarith
  have htH : H ≤ t := by
    have hu := htop.trans (Real.rpow_le_rpow_of_exponent_le ht' (by linarith : 1-α/1000 ≤ 1))
    rw [Real.rpow_one] at hu
    exact_mod_cast hu
  have hBB : H ≤ B^2 := by
    have he := (Real.rpow_le_rpow_of_exponent_le ht' (by norm_num : (1:ℝ) ≤ 17/10)).trans
      (sqMJumpBase_square hα ht)
    rw [Real.rpow_one] at he
    exact htH.trans (by exact_mod_cast he)
  have hj (j : ℕ) : Real.log (sqMJump B H j) ≤ (t:ℝ)^(9/10-α/3000)/D := by
    refine (sqMJump_cost hB (by omega) hBB htH (hBH.trans htH) hl j).trans
      ((le_div_iff₀ hD).mpr (le_trans ?_ h₂))
    have hb' : (B:ℝ) ≤ 2*(t:ℝ)^(9/10-α/2000) := by linarith
    linarith only [mul_le_mul_of_nonneg_right hb'
      (show 0 ≤ Real.log (t:ℝ)^2*D by positivity)]
  refine ⟨hB,by change B ≤ H; omega,htH,hj,?_⟩
  intro j
  unfold sqMSteps
  rw [Nat.cast_prod,Real.log_prod]
  · simpa only [sum_const,card_range,nsmul_eq_mul] using
      sum_le_sum (s:=range j) (fun i _ => hj i)
  · exact fun i _ => (Nat.cast_pos.mpr (sqMJump_pos _ _ _) : (0:ℝ) < _).ne'

end



section
open Finset

variable {ι κ π σ X : Type*} [Fintype κ]
  {V₀ V : Submodule ℝ (ι → ℝ)} {w : ι → κ → ℤ} {R : π → κ → ℤ}
  {b : κ → ℝ} {z : ι → ℤ} {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {δ γ β η : ℝ} {J K M : ℕ}


noncomputable def SqRdRaw (w : ι → κ → ℤ) (z : ι → ℤ)
    (x : κ → ℝ) (l t : ℝ) (i : ι) : ℝ :=
  SqCvEval w x i + (z i : ℝ) * l + t

def SqRdBase (V₀ : Submodule ℝ (ι → ℝ)) (w : ι → κ → ℤ) (R : π → κ → ℤ)
    (b : κ → ℝ) (z : ι → ℤ) : Prop :=
  (∀ p, SqAnMod (SqCvEval R b p) = 0) ∧
  ∀ y, y ∈ V₀ ↔ ∃ x l t, SqCvEval R (x-l • b) = 0 ∧ y = SqRdRaw w z x l t


theorem SqRdBase.mk (hr : ∀ p, SqAnMod (SqCvEval R b p) = 0)
    (h : ∀ y, y ∈ V₀ ↔ ∃ x l t, SqCvEval R x = 0 ∧
       ∀ i, y i = SqCvEval w x i + ((z i : ℝ)+SqCvEval w b i)*l + t) :
    SqRdBase V₀ w R b z := by
  refine ⟨hr, fun y => ?_⟩
  rw [h]
  constructor
  · rintro ⟨x,l,t,hx,he⟩
    refine ⟨x+l • b,l,t,by simpa using hx,funext (fun i => ?_)⟩
    simp only [SqRdRaw, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    ring
  · rintro ⟨x,l,t,hx,rfl⟩
    refine ⟨x-l • b,l,t,hx,fun i => ?_⟩
    simp only [SqRdRaw, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem SqRdRaw.sub (w : ι → κ → ℤ) (z : ι → ℤ) (x x' : κ → ℝ)
    (l l' t t' : ℝ) :
    SqRdRaw w z x l t - SqRdRaw w z x' l' t' = SqRdRaw w z (x-x') (l-l') (t-t') := by
  funext i
  simp only [SqRdRaw, map_sub, Pi.sub_apply]
  ring

theorem SqRdRaw.mod_eq {x x' : κ → ℝ} {l l' t t' : ℝ}
    (hx : ∀ j, SqAnMod (x j) = SqAnMod (x' j))
    (hl : SqAnMod l = SqAnMod l') (ht : SqAnMod t = SqAnMod t') (i : ι) :
    SqAnMod (SqRdRaw w z x l t i) = SqAnMod (SqRdRaw w z x' l' t' i) := by
  simp only [SqRdRaw, map_add, SqRd_mod_eval w hx, SqAnMod_zsmul, hl, ht]

theorem SqRd_scalar_mod {q l l' : ℝ} (hq : SqAnMod q = 0) (hl : SqAnMod l = SqAnMod l') :
    SqAnMod (l*q) = SqAnMod (l'*q) := by
  obtain ⟨k,rfl⟩ := SqAnMod_zero.mp hq
  rw [mul_comm, SqAnMod_zsmul, hl, mul_comm, SqAnMod_zsmul]



theorem SqRdBase.lift (h : SqRdBase V₀ w R b z)
    (hb : ∀ j, |b j| ≤ β) (hγ : 0 ≤ γ)
    (hr : SqRdMeshBound (SqCvEval R) (δ+γ*β) (1/2))
    {x : κ → ℝ} {l : ℝ} (hc : SqCvEval R (x-l • b) = 0)
    {x' : κ → ℝ} {l' : ℝ} (hx : ∀ j, SqAnMod (x j) = SqAnMod (x' j))
    (hl : SqAnMod l = SqAnMod l') (hx' : ∀ j, |x' j| ≤ δ) (hl' : |l'| ≤ γ) :
    SqCvEval R (x'-l' • b) = 0 := by
  have hh (j : κ) : |(x'-l' • b) j| ≤ δ+γ*β := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans (add_le_add (hx' j) ?_)
    rw [abs_mul]
    exact mul_le_mul hl' (hb j) (abs_nonneg _) hγ
  funext p
  apply SqRd_mod_eq
  · rw [← hc]
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      SqRd_mod_eval R hx, SqRd_scalar_mod (h.1 p) hl]
  · simpa only [Pi.zero_apply, sub_zero] using
      (hr _ hh p).trans_lt (by norm_num : (1:ℝ)/2 < 1)

def SqRdNear (V₀ : Submodule ℝ (ι → ℝ)) (y y' : ι → ℝ) : Prop :=
  ∃ v ∈ V₀, (∀ i, SqAnMod (y i - y' i) = SqAnMod (v i)) ∧ ∀ i, |v i| ≤ 3/10

theorem SqRdBase.close (h : SqRdBase V₀ w R b z)
    (hb : ∀ j, |b j| ≤ β) (hγ : 0 ≤ γ)
    (hr : SqRdMeshBound (SqCvEval R) (δ+γ*β) (1/2))
    (hw : SqRdMeshBound (SqCvEval w) δ (1/10)) (hz : ∀ i, |(z i : ℝ)| * γ ≤ 1/10)
    {x : κ → ℝ} {l t : ℝ} (hc : SqCvEval R (x-l • b) = 0)
    (hx : ∀ j, ‖SqAnMod (x j)‖ ≤ δ) (hl : ‖SqAnMod l‖ ≤ γ) (ht : ‖SqAnMod t‖ ≤ 1/10) :
    ∃ v ∈ V₀, (∀ i, SqAnMod (SqRdRaw w z x l t i) = SqAnMod (v i)) ∧
      ∀ i, |v i| ≤ 3/10 := by
  let x' := fun j => SqAnCenter (SqAnMod (x j))
  let l' := SqAnCenter (SqAnMod l)
  let t' := SqAnCenter (SqAnMod t)
  have he : ∀ j, SqAnMod (x j) = SqAnMod (x' j) := fun j => (SqAnCenter_mod _).symm
  have he' : SqAnMod l = SqAnMod l' := (SqAnCenter_mod _).symm
  have ha : ∀ j, |x' j| ≤ δ := fun j => (SqAnCenter_abs _).trans_le (hx j)
  have hl' : |l'| ≤ γ := (SqAnCenter_abs _).trans_le hl
  have ht' : |t'| ≤ 1/10 := (SqAnCenter_abs _).trans_le ht
  have hv := h.lift hb hγ hr hc he he' ha hl'
  refine ⟨SqRdRaw w z x' l' t', (h.2 _).mpr ⟨_,_,_,hv,rfl⟩,
    SqRdRaw.mod_eq he he' (SqAnCenter_mod _).symm, fun i => ?_⟩
  have hz' : |(z i : ℝ)*l'| ≤ 1/10 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hl' (abs_nonneg _)).trans (hz i)
  unfold SqRdRaw
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  linarith [hw x' ha i]

theorem SqRdBase.cover (h : SqRdBase V₀ w R b z) (hb : ∀ j, |b j| ≤ β)
    (hδ : 0 < δ) (hγ : 0 < γ) (hJ : 1 < J*δ) (hK : 1 < K*γ)
    (hr : SqRdMeshBound (SqCvEval R) (δ+γ*β) (1/2))
    (hw : SqRdMeshBound (SqCvEval w) δ (1/10)) (hz : ∀ i, |(z i : ℝ)| * γ ≤ 1/10)
    (y : X → ι → ℝ) (hy : ∀ i, y i ∈ V₀) :
    SqAnCover (J^Fintype.card κ * (K*11)) (fun s t => SqRdNear V₀ (y s) (y t)) := by
  choose x l g hrel he using fun i => (h.2 _).mp (hy i)
  have hx := SqAnCover_vector (r := fun j (s t : X) =>
    ‖SqAnMod (x s j) - SqAnMod (x t j)‖ ≤ δ)
    (fun j => SqAnCircleMesh (fun s => SqAnMod (x s j)) hδ hJ)
  have hl := SqAnCircleMesh (fun s => SqAnMod (l s)) hγ hK
  have hg := SqAnCircleMesh (n := 11) (fun s => SqAnMod (g s))
    (by norm_num : (0:ℝ) < 1/10) (by norm_num)
  refine SqAnCover_mono (SqAnCover_prod hx (SqAnCover_prod hl hg)) le_rfl ?_
  intro s t hst
  have hm : SqCvEval R (x s - x t - (l s - l t) • b) = 0 := by
    rw [show (x s - x t - (l s - l t) • b) = (x s-l s • b) - (x t-l t • b) by
      rw [sub_smul]; abel, map_sub, hrel, hrel, sub_zero]
  have hc := h.close hb hγ.le hr hw hz (t := g s - g t) hm
    (fun j => by simpa only [Pi.sub_apply, map_sub] using hst.1 j)
    (by simpa only [map_sub] using hst.2.1)
    (by simpa only [map_sub] using hst.2.2)
  obtain ⟨v,hv,hv',hb'⟩ := hc
  refine ⟨v,hv,fun i => ?_,hb'⟩
  have hey : y s - y t = _ := (congrArg₂ (·-·) (he s) (he t)).trans (SqRdRaw.sub ..)
  change SqAnMod ((y s-y t) i) = _
  rw [hey, hv']

end



section
open Finset

variable {ι κ π σ : Type*} [Fintype ι] {V₀ V : Submodule ℝ (ι → ℝ)}
  {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ} {N M : ℕ}

theorem SqRd_sign {r s : ℝ} (hr : |r| ≤ 1/2) (hs : |s| ≤ 1/2)
    (he : decide (0 ≤ r) = decide (0 ≤ s)) : |r-s| ≤ 1/2 := by
  have hh : 0 ≤ r ↔ 0 ≤ s := by simpa using he
  have hr' := abs_le.mp hr
  have hs' := abs_le.mp hs
  rcases le_or_gt 0 r with h | h
  · rw [abs_le]
    constructor <;> linarith [hh.mp h]
  · have h' := mt hh.mpr h.not_ge
    rw [abs_le]
    constructor <;> linarith

theorem SqRdTagBox.card (hv : V₀ ≤ V)
    (hc : ∀ (T : Finset (ι → ℤ)) (y : (ι → ℤ) → ι → ℝ), (∀ n ∈ T, y n ∈ V₀) →
      SqAnCover N (fun n m : ↥T => SqRdNear V₀ (y n) (y m)))
    (hf : SqRdFamily V S x) (hb : SqRdTagBox V₀ V x (1/10) S) :
    S.card ≤ N * 2^Fintype.card ι := by
  classical
  obtain ⟨y,z,hy,hz⟩ := hb
  obtain ⟨c,hc⟩ := hc S y (fun n hn => (hy n hn).1)
  let code : ↥S → Fin N × (ι → Bool) := fun n => (c n, fun i => decide (0 ≤ x n i))
  have hinj : Function.Injective code := by
    intro n m he
    have hc' : c n = c m := congrArg Prod.fst he
    have hs (i : ι) : decide (0 ≤ x n i) = decide (0 ≤ x m i) :=
      congrFun (congrArg Prod.snd he) i
    obtain ⟨v,hv',hm,hv''⟩ := hc n m hc'
    have hne := (hf _ n.prop).1
    have hme := (hf _ m.prop).1
    apply Subtype.ext
    apply (hf _ n.prop).2.2 _ m.prop
    apply SqRd_cell_eq hne hme
      (V.add_mem (hv hv') (V.sub_mem (hy _ n.prop).2.1 (hy _ m.prop).2.1))
    · intro i
      have hh := hm i
      rw [map_sub] at hh
      simp only [Pi.add_apply, Pi.sub_apply, map_sub, (hy _ n.prop).2.2,
        (hy _ m.prop).2.2, map_add, ← hh]
      abel
    · exact fun i => SqRd_sign (hne.2 i) (hme.2 i) (hs i)
    · intro i
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (abs_add_le _ _).trans_lt (by linarith [hv'' i, hz _ n.prop _ m.prop i])
  simpa using Fintype.card_le_of_injective code hinj

theorem SqRdShear.global [Fintype σ] {η : ℝ}
    (h : SqRdShear V₀ V D) (hη : 0 < η) (hn : 1 ≤ M*η)
    (hd : SqRdMeshBound D η (1/10))
    (hc : ∀ (T : Finset (ι → ℤ)) (y : (ι → ℤ) → ι → ℝ), (∀ n ∈ T, y n ∈ V₀) →
      SqAnCover N (fun n m : ↥T => SqRdNear V₀ (y n) (y m))) :
    SqRdGlobal V (M^Fintype.card σ * (N * 2^Fintype.card ι)) := by
  intro S x hf
  exact h.split hf hη hn hd _ (fun _ ht _ hb => hb.card h.1 hc (hf.mono ht))



theorem SqRd_global [Fintype κ] [Fintype σ]
    {w : ι → κ → ℤ} {R : π → κ → ℤ} {b : κ → ℝ} {z : ι → ℤ}
    {δ γ β η : ℝ} {J K : ℕ} (h : SqRdBase V₀ w R b z) (hs : SqRdShear V₀ V D)
    (hb : ∀ j, |b j| ≤ β) (hδ : 0 < δ) (hγ : 0 < γ) (hη : 0 < η)
    (hJ : 1 < J*δ) (hK : 1 < K*γ) (hM : 1 ≤ M*η)
    (hr : SqRdMeshBound (SqCvEval R) (δ+γ*β) (1/2))
    (hw : SqRdMeshBound (SqCvEval w) δ (1/10)) (hz : ∀ i, |(z i : ℝ)| * γ ≤ 1/10)
    (hd : SqRdMeshBound D η (1/10)) :
    SqRdGlobal V (M^Fintype.card σ * ((J^Fintype.card κ * (K*11)) * 2^Fintype.card ι)) :=
  hs.global hη hM hd (fun T y hy => h.cover hb hδ hγ hJ hK hr hw hz
    (fun n : ↥T => y n) (fun n => hy n n.prop))



theorem SqRd_global_price {a m d r J K M : ℕ} {e s t H : ℝ}
    (hm : (M:ℝ) ≤ Real.exp e) (hj : (J:ℝ) ≤ Real.exp s)
    (hk : (K:ℝ)*22 ≤ Real.exp t)
    (hsize : r*e + d*s + t + m ≤ (a:ℝ)*H/2) :
    2 * ((M^r * ((J^d * (K*11)) * 2^m) : ℕ) : ℝ) ≤ Real.exp ((a:ℝ)*H/2) := by
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  apply le_trans _ (Real.exp_le_exp.mpr hsize)
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    show Real.exp (m:ℝ) = Real.exp 1 ^ m by simp]
  push_cast
  calc
    _ = (M:ℝ)^r * (J:ℝ)^d * ((K:ℝ)*22) * 2^m := by ring
    _ ≤ _ := by gcongr

end




section

variable {L G E Y Λ u ε R H P B m θ : ℝ} {T : ℕ}

theorem SqRd_integer_scale (hE : 0 < E) (he : E ≤ Y) :
    ∃ T : ℕ, 0 < T ∧ (T:ℝ)^2*E ≤ Y ∧ Y ≤ 4*((T:ℝ)^2*E) := by
  let t := Real.sqrt (Y/E)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr ((one_le_div hE).mpr he)
  let T := ⌊t⌋₊
  have ht' : 1 ≤ T := Nat.le_floor (by simpa using ht : ((1:ℕ):ℝ) ≤ t)
  have hT : (1:ℝ) ≤ T := by exact_mod_cast ht'
  have heq : t^2 * E = Y := by
    have := hE.trans_le he
    rw [show t = Real.sqrt (Y/E) from rfl,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hE.ne']
  have hu : t ≤ 2*T := by
    have hh : t < (T:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hl : (T:ℝ) ≤ t := Nat.floor_le (zero_le_one.trans ht)
  refine ⟨T,ht',?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) hE.le).trans_eq heq
  · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans ht) hu 2) hE.le
    linarith

theorem SqRd_scale_lower (hL : 0 < L) (hLE : L ≤ E)
    (ht : 0 < T) (hT : (T:ℝ)^2*E ≤ Y)
    (hy : 128000000*Y ≤ m*Λ) (he : 640000*ε^2*Y ≤ L) :
    2*ε ≤ 1/(400*(T:ℝ)) ∧ 800*E ≤ m * (Λ*(1/(400*(T:ℝ)))^2) := by
  have ht' : 0 < (T:ℝ) := by positivity
  have hE := hL.trans_le hLE
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ zero_le_one
    apply le_of_mul_le_mul_right _ hE
    linarith only [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 640000*ε^2),he,hLE]
  · rw [div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith

theorem SqRd_scale_upper (hΛ : 0 < Λ) (hu : 0 ≤ u) (hEG : E ≤ G) (ht : 0 < T)
    (hT : Y ≤ 4*((T:ℝ)^2*E)) (hE : 0 < E) (hg : Λ^2*G ≤ 160000*u^2*Y) :
    1/(400*(T:ℝ)) ≤ 2*u/Λ := by
  rw [div_le_div_iff₀ (by positivity) hΛ]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ hE
  linarith only [mul_le_mul_of_nonneg_left hEG (sq_nonneg Λ),hg,
    mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 160000*u^2)]

theorem SqRd_scale (hΛ : 0 < Λ) (hu : 0 ≤ u) (hL : 0 < L) (hLE : L ≤ E)
    (hEG : E ≤ G) (hGY : G ≤ Y) (hy : 128000000*Y ≤ m*Λ)
    (he : 640000*ε^2*Y ≤ L) (hg : Λ^2*G ≤ 160000*u^2*Y)
    (hR : 0 ≤ R) (hH : R*Y ≤ H) (hP : 0 ≤ P) (hB : 64*B ≤ Y*P) :
    ∃ (T : ℕ) (θ : ℝ), 0 < T ∧ 0 < θ ∧ θ ≤ 2*u/Λ ∧ 2*ε ≤ θ ∧
      800*E ≤ m*(Λ*θ^2) ∧ (T:ℝ)*(2*θ) ≤ 1/200 ∧
      (T:ℝ)^2*(R*E) ≤ H ∧ 16*B ≤ (T:ℝ)^2*(P*E) := by
  have hE := hL.trans_le hLE
  obtain ⟨T,ht,hT,hT'⟩ := SqRd_integer_scale hE (hEG.trans hGY)
  obtain ⟨hε,hθ⟩ := SqRd_scale_lower hL hLE ht hT hy he
  refine ⟨T,1/(400*(T:ℝ)),ht,by positivity,SqRd_scale_upper hΛ hu hEG ht hT' hE hg,
    hε,hθ,?_,?_,?_⟩
  · apply le_of_eq
    have ht' : (T:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · linarith only [hH,mul_le_mul_of_nonneg_left hT hR]
  · linarith only [hB,mul_le_mul_of_nonneg_right hT' hP]

end




section
open Finset
open scoped Classical

variable {A T ι : Type*}

noncomputable def SqRdDrop (Z : Finset A) : (A → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun x j := if j ∈ Z then 0 else x j
  map_add' x y := by
    funext j
    by_cases h : j ∈ Z <;> simp [h]
  map_smul' t x := by
    funext j
    by_cases h : j ∈ Z <;> simp [h]

noncomputable def SqRdKeep (Z : Finset A) (x : A → ℝ) (j : A) :=
  if j ∈ Z then  x j else 0

theorem SqRdDrop_apply (Z : Finset A) (x : A → ℝ) (j : A) :
    SqRdDrop Z x j = if j ∈ Z then 0 else x j := rfl

theorem SqRdDrop_empty (x : A → ℝ) : SqRdDrop ∅ x = x := by
  ext j
  simp [SqRdDrop_apply]

theorem SqRdDrop_add_keep (Z : Finset A) (x : A → ℝ) :
    SqRdDrop Z x + SqRdKeep Z x = x := by
  ext j
  by_cases h : j ∈ Z <;> simp [SqRdDrop_apply, SqRdKeep, h]

theorem SqRdDrop_sup (Z : Finset A) (x : A → ℝ) (j : A) :
    |SqRdDrop Z x j| ≤ |x j| := by
  by_cases h : j ∈ Z <;> simp [SqRdDrop_apply, h]

variable [Fintype A]

theorem SqRdSq_mono {x y : A → ℝ} (h : ∀ j, |x j| ≤ |y j|) :
    SqPrSq x ≤ SqPrSq y := sum_le_sum (fun j _ => sq_le_sq.mpr (h j))

theorem SqRdDrop_mono {Z Z' : Finset A} (h : Z ⊆ Z') (x : A → ℝ) :
    SqPrSq (SqRdDrop Z' x) ≤ SqPrSq (SqRdDrop Z x) := by
  refine SqRdSq_mono (fun j => ?_)
  by_cases h' : j ∈ Z'
  · simp [SqRdDrop_apply,h']
  · have hj : j ∉ Z := fun hh => h' (h hh)
    simp [SqRdDrop_apply,h',hj]

theorem SqRdDrop_sq (Z : Finset A) (x : A → ℝ) :
    SqPrSq (SqRdDrop Z x) ≤ SqPrSq x := SqRdSq_mono (SqRdDrop_sup Z x)

theorem SqRdSq_add (x y : A → ℝ) :
    SqPrSq (x+y) ≤ 2 * (SqPrSq x + SqPrSq y) := by
  simp only [SqPrSq, Pi.add_apply, ← sum_add_distrib, mul_sum]
  exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (x i - y i)])

theorem SqRdSq_sub (x y : A → ℝ) :
    SqPrSq (x-y) ≤ 2 * (SqPrSq x + SqPrSq y) := by
  simp only [SqPrSq, Pi.sub_apply, ← sum_add_distrib, mul_sum]
  exact sum_le_sum (fun i _ => by nlinarith [sq_nonneg (x i + y i)])

theorem SqRdSq_smul (t : ℝ) (x : A → ℝ) :
    SqPrSq (t • x) = t^2 * SqPrSq x := SqPrSq_scale x t

theorem SqRdSq_para (x y : A → ℝ) :
    SqPrSq (x-y) + 4 * SqPrSq ((2:ℝ)⁻¹ • (x+y)) = 2 * (SqPrSq x + SqPrSq y) := by
  simp only [SqPrSq, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem SqRdSq_sum (S : Finset ι) (x : ι → A → ℝ) :
    SqPrSq (∑ i ∈ S, x i) ≤ (S.card:ℝ) * ∑ i ∈ S, SqPrSq (x i) := by
  simp only [SqPrSq, Finset.sum_apply]
  rw [sum_comm (s := S), mul_sum]
  exact sum_le_sum fun _ _ => sq_sum_le_card_mul_sum_sq

theorem SqRdSq_lone (Z : Finset A) (x : A → ℝ) :
    ∑ j ∈ Z, |x j| ≤ Real.sqrt ((Z.card:ℝ) * SqPrSq x) := by
  apply (Real.le_sqrt_of_sq_le ?_)
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp only [sq_abs]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

variable [Fintype T]

noncomputable def SqRdWord (i : ι → T → A) (c : ι → T → ℝ) :
    (A → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x w := SqPrEval (i w) (c w) x
  map_add' x y := funext (fun w => SqPrEval_add (i w) (c w) x y)
  map_smul' t x := funext (fun w => SqPrEval_scale (i w) (c w) x t)

omit [Fintype A] in
theorem SqRdWord_apply (i : ι → T → A) (c : ι → T → ℝ) (x : A → ℝ) (w : ι) :
    SqRdWord i c x w = SqPrEval (i w) (c w) x := rfl

omit [Fintype A] in
theorem SqRdWord_bound (i : ι → T → A) {c : ι → T → ℝ} (hc : ∀ w j, |c w j| ≤ 1)
    {x : A → ℝ} {M : ℝ} (hx : ∀ j, |x j| ≤ M) (w : ι) :
    |SqRdWord i c x w| ≤ Fintype.card T * M :=
  SqPrEval_sup (i w) (hc w) hx

end



section
open Finset

variable {ι : Type*} [Fintype ι] {Λ u δ ε E θ τ : ℝ} {M : ℕ} {x y v b : ι → ℝ}

noncomputable def SqRdMiss (τ : ℝ) (v : ι → ℝ) : Finset ι :=
  univ.filter (fun i => τ ≤ ‖SqAnMod (v i)‖)

def SqRdRegular (τ : ℝ) (v : ι → ℝ) : Prop :=
  100 * (SqRdMiss τ v).card ≤ Fintype.card ι

omit [Fintype ι] in
theorem SqRd_mod_error {p q r : ℝ} (he : SqAnMod p = SqAnMod (q+r)) :
    ‖SqAnMod q‖ ≤ |p| + |r| := by
  have hh : SqAnMod q = SqAnMod p - SqAnMod r := by rw [he, map_add, add_sub_cancel_right]
  rw [hh]
  exact (norm_sub_le _ _).trans (add_le_add (SqAnMod_norm _) (SqAnMod_norm _))

theorem SqRd_regular_pair (hΛ : 0 < Λ) (hu : 0 ≤ u) (hθ : 0 < θ)
    (ht : θ ≤ 2*u/Λ) (hp : 800*E ≤ Fintype.card ι * (Λ*θ^2))
    (hM : (M:ℝ) * (2*θ) ≤ τ) (hx : SqRdEnergy Λ u x ≤ E) (hy : SqRdEnergy Λ u y ≤ E)
    (he : ∀ i, SqAnMod (x i - y i) = SqAnMod (v i + b i)) (hb : ∀ i, |b i| ≤ θ)
    (hM0 : 0 < M) :
    SqRdRegular τ ((M:ℝ) • v) := by
  let S := SqRdMiss τ ((M:ℝ) • v)
  have hc : ∀ i ∈ S, Λ*θ^2/4 ≤ SqCvH Λ u (x i) + SqCvH Λ u (y i) := by
    intro i hi
    have hh : τ ≤ ‖SqAnMod ((M:ℝ)*v i)‖ := (mem_filter.mp hi).2
    rw [SqAnMod_nsmul] at hh
    have hv : 2*θ ≤ ‖SqAnMod (v i)‖ := le_of_mul_le_mul_left
      ((hM.trans hh).trans norm_nsmul_le) (by exact_mod_cast hM0)
    have hxy : θ ≤ |x i-y i| := by linarith [SqRd_mod_error (he i), hb i]
    exact SqCvH_pair_small hΛ hu ((abs_of_pos hθ).trans_le hxy) ((abs_of_pos hθ).trans_le ht)
  have hh := (SqPr_lower hc).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => add_nonneg (SqCvH_nonneg hΛ hu (x i)) (SqCvH_nonneg hΛ hu (y i))))
  rw [sum_add_distrib] at hh
  unfold SqRdEnergy at hx hy
  have hg : (100:ℝ) * S.card ≤ Fintype.card ι := by
    apply le_of_mul_le_mul_right _ (show 0 < Λ*θ^2 by positivity)
    linarith only [hh,hp,hx,hy]
  change 100 * S.card ≤ Fintype.card ι
  exact_mod_cast hg

omit [Fintype ι] in
theorem SqRd_point_pair (hΛ : 0 < Λ) (hu : 0 ≤ u)
    {r s t d : ℝ} (hc : SqAnMod (r-s) = SqAnMod (t+d)) (ht : |t| ≤ δ)
    (hd : |d| ≤ ε) (hδ : δ+ε ≤ 1/2) (hsmall : δ+ε ≤ 2*u/Λ) :
    Λ*t^2 ≤ 8*(SqCvH Λ u r + SqCvH Λ u s) + 2*Λ*ε^2 := by
  have hb := (abs_add_le t d).trans (add_le_add ht hd)
  have he : |t+d| ≤ |r-s| := by
    rw [← SqAnMod_short (hb.trans hδ), ← hc]
    exact SqAnMod_norm _
  have hh := SqCvH_pair_small hΛ hu he (hb.trans hsmall)
  have hs : d^2 ≤ ε^2 := sq_le_sq.mpr (hd.trans (le_abs_self _))
  have hs' : t^2 ≤ 2*(t+d)^2+2*ε^2 := by nlinarith [sq_nonneg (t+2*d)]
  linarith only [hh,mul_le_mul_of_nonneg_left hs' hΛ.le]

theorem SqRd_pair_energy (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (hδ : δ+ε ≤ 1/2) (hsmall : δ+ε ≤ 2*u/Λ)
    (hx : SqRdEnergy Λ u x ≤ E) (hy : SqRdEnergy Λ u y ≤ E)
    (he : ∀ i, SqAnMod (x i-y i) = SqAnMod (v i+b i)) (hb : ∀ i, |b i| ≤ ε)
    (herr : (Fintype.card ι:ℝ) * (Λ*ε^2) ≤ E)
    (htail : Λ * (∑ i ∈ univ.filter (fun i => δ ≤ |v i|), v i ^ 2) ≤ E) :
    Λ * SqPrSq v ≤ 19*E := by
  have hh : ∀ i, Λ*v i^2 ≤ 8*(SqCvH Λ u (x i)+SqCvH Λ u (y i)) + 2*Λ*ε^2 +
      (if δ ≤ |v i| then Λ*v i^2 else 0) := by
    intro i
    split
    · exact le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (SqCvH_nonneg hΛ hu _) (SqCvH_nonneg hΛ hu _)))
        (by positivity))
    · rw [add_zero]
      exact SqRd_point_pair hΛ hu (he i) (le_of_not_ge ‹¬ δ ≤ |v i|›) (hb i) hδ hsmall
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ, ← sum_filter] at hs
  unfold SqRdEnergy at hx hy
  unfold SqPrSq
  linarith only [hs,hx,hy,herr,htail]

end



section
open Finset
open scoped Classical

variable {ι T A : Type*} [Fintype T]

noncomputable def SqRdMultiplicity (i : ι → T → A) (S : Finset ι) (a : A) : ℝ :=
  ∑ w ∈ S, ∑ j : T, if i w j = a then (1:ℝ) else 0

theorem SqRdMultiplicity_nonneg (i : ι → T → A) (S : Finset ι) (a : A) :
    0 ≤ SqRdMultiplicity i S a :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

theorem SqRdMultiplicity_hits (i : ι → T → A) (S : Finset ι) (Z : Finset A) :
    ∑ a ∈ Z, SqRdMultiplicity i S a = ∑ w ∈ S, (SqPrHits (i w) Z : ℝ) := by
  unfold SqRdMultiplicity
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  simp [SqPrHits, eq_comm]

theorem SqRdMultiplicity_eval (i : ι → T → A) {c : ι → T → ℝ} (hc : ∀ w j, |c w j| ≤ 1)
    (S : Finset ι) (Z : Finset A) (x : A → ℝ) :
    ∑ w ∈ S, |SqRdWord i c (SqRdKeep Z x) w| ≤
      ∑ a ∈ Z, SqRdMultiplicity i S a * |x a| := by
  simp only [SqRdMultiplicity, sum_mul]
  rw [sum_comm (s := Z)]
  refine sum_le_sum (fun w _ => (SqPrEval_abs (i w) (hc w) (SqRdKeep Z x)).trans ?_)
  rw [sum_comm]
  refine sum_le_sum (fun j _ => ?_)
  simp [SqRdKeep, ite_mul, apply_ite abs, eq_comm]

variable [Fintype A] {i : ι → T → A} {c : ι → T → ℝ} {S : Finset ι}
    {h k C y u d : ℝ} {Z : Finset A} {x : A → ℝ}


theorem SqRd_heavy (hinc : SqPrInc i h k C) (hy : h ≤ y) (hy0 : 0 ≤ y)
    (hk : k * Fintype.card T * Z.card ≤ y * Fintype.card A)
    (hh : ∀ a ∈ Z, C < SqRdMultiplicity i S a) :
    ∑ a ∈ Z, SqRdMultiplicity i S a ≤ y * S.card := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · simpa using mul_nonneg hy0 (Nat.cast_nonneg (α := ℝ) S.card)
  by_contra! hle
  have ht := sum_lt_sum_of_nonempty hZ hh
  rw [sum_const, nsmul_eq_mul, mul_comm, SqRdMultiplicity_hits] at ht
  rw [SqRdMultiplicity_hits] at hle
  refine ht.not_ge (hinc Z S ?_ ?_)
  · exact (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg _)).trans hle.le
  · exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans
      (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hle.le (Nat.cast_nonneg _))

theorem SqRd_weighted (hinc : SqPrInc i h k C) (hc : ∀ w j, |c w j| ≤ 1)
    (hy : h ≤ y) (hy0 : 0 ≤ y) (hk0 : 0 ≤ k) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hk : k * Fintype.card T * Z.card ≤ y * Fintype.card A)
    (hx : ∀ a ∈ Z, |x a| ≤ u) (S : Finset ι) :
    ∑ w ∈ S, |SqRdWord i c (SqRdKeep Z x) w| ≤
      y*S.card*u + C * Real.sqrt ((Z.card:ℝ) * SqPrSq x) := by
  let I := Z.filter fun a => C < SqRdMultiplicity i S a
  have hi : I ⊆ Z := filter_subset _ _
  have hk' : k * Fintype.card T * I.card ≤ y * Fintype.card A :=
    le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi)) (by positivity)) hk
  have hh : ∑ a ∈ I, SqRdMultiplicity i S a ≤ y*S.card :=
    SqRd_heavy hinc hy hy0 hk' (fun a ha => (mem_filter.mp ha).2)
  apply (SqRdMultiplicity_eval i hc S Z x).trans
  rw [← sum_sdiff hi]
  have hi1 : ∑ a ∈ I, SqRdMultiplicity i S a * |x a| ≤ y*S.card*u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hh hu)
    rw [sum_mul]
    exact sum_le_sum fun a ha =>
      mul_le_mul_of_nonneg_left (hx a (hi ha)) (SqRdMultiplicity_nonneg _ _ _)
  have hi2 : ∑ a ∈ Z \ I, SqRdMultiplicity i S a * |x a| ≤
      C * Real.sqrt ((Z.card:ℝ) * SqPrSq x) := by
    have hh' : ∑ a ∈ Z \ I, |x a| ≤ ∑ a ∈ Z, |x a| :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh'.trans (SqRdSq_lone _ _)) hC)
    rw [mul_sum]
    refine sum_le_sum (fun a ha => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact le_of_not_gt fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
  exact (add_le_add hi2 hi1).trans_eq (add_comm _ _)

theorem SqRd_exceptional_count (hinc : SqPrInc i h k C) (hc : ∀ w j, |c w j| ≤ 1)
    (hy : h ≤ y) (hy0 : 0 ≤ y) (hk0 : 0 ≤ k) (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hk : k * Fintype.card T * Z.card ≤ y * Fintype.card A)
    (hx : ∀ a ∈ Z, |x a| ≤ u) (hyu : y*u ≤ 1/80)
    (hs : ∀ w ∈ S, 1/40 ≤ |SqRdWord i c (SqRdKeep Z x) w|) :
    (S.card:ℝ) ≤ 80 * C * Real.sqrt ((Z.card:ℝ) * SqPrSq x) := by
  have hhi := SqRd_weighted hinc hc hy hy0 hk0 hC hu hk hx S
  have hlo := SqPr_lower hs
  linarith only [hhi, hlo, mul_le_mul_of_nonneg_right hyu (Nat.cast_nonneg (α := ℝ) S.card)]

end




section
open Finset
open scoped Classical

variable {ι T A : Type*} [Fintype ι] [Fintype A]

def SqRdOff (z : ℕ) (r : ℝ) (v : A → ℝ) : Prop :=
  ∃ Z : Finset A, Z.card ≤ z ∧ SqPrSq (SqRdDrop Z v) ≤ r


def SqRdSpike (K : Submodule ℝ (A → ℝ)) (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ))
    (Λ u E R M ε : ℝ) (z : ℕ) (r N : ℝ) : Prop :=
  ∀ (v : A → ℝ), v ∈ K → SqPrSq v ≤ R → (∀ j, |v j| ≤ M) → SqRdOff z r v →
    ∀ x y b : ι → ℝ, SqRdEnergy Λ u x ≤ E → SqRdEnergy Λ u y ≤ E →
    (∀ i, SqAnMod (x i - y i) = SqAnMod (W v i + b i)) → (∀ i, |b i| ≤ ε) →
      ((SqPrSpikes univ (W v) (1/20)).card : ℝ) ≤ N

variable [Fintype T] {i : ι → T → A} {c : ι → T → ℝ}
  {K : Submodule ℝ (A → ℝ)} {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {Λ u E R M ε r N B C H δ h k y P : ℝ} {z : ℕ}

theorem SqRd_spike_small (hΛ : 0 < Λ) (hu : 0 ≤ u) (hC : 0 ≤ C)
    (hδ : δ+ε ≤ 1/2) (hsmall : δ+ε ≤ 2*u/Λ)
    (herr : (Fintype.card ι:ℝ) * (Λ*ε^2) ≤ E)
    (hdr : ∀ v ∈ K, SqRdOff z r v → SqPrSq v ≤ B)
    (hs : SqPrStrong i c M B δ C)
    (ht : Λ * (C * Fintype.card T * B) ≤ E)
    (hp : ∀ v, SqPrSq v ≤ B → (∀ j, |v j| ≤ M) →
      Λ * SqPrSq (SqRdWord i c v) ≤ 19*E →
      ((SqPrSpikes univ (SqRdWord i c v) (1/20)).card : ℝ) ≤ N) :
    SqRdSpike K (SqRdWord i c) Λ u E R M ε z r N := by
  intro v hv _ hsup hoff x y b hx hy he hb
  have hB := hdr v hv hoff
  apply hp v hB hsup
  refine SqRd_pair_energy hΛ hu hδ hsmall hx hy he hb herr ?_
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ hΛ.le
  let F := SqPrSpikes univ (SqRdWord i c v) δ
  exact (hs v hsup hB F (fun _ hw => (SqPrSpikes_mem.mp hw).2)).trans
    (mul_le_mul_of_nonneg_left hB (by positivity))

def SqRdFlat (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (M r C : ℝ) : Prop :=
  ∀ v, (∀ a, |v a| ≤ M) → SqPrSq v ≤ r →
    ((SqPrSpikes univ (W v) (1/40)).card : ℝ) ≤ C

omit [Fintype T] [Fintype A] in
theorem SqRd_spike_split (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (Z : Finset A) (v : A → ℝ) :
    (SqPrSpikes univ (W v) (1/20)).card ≤
      (SqPrSpikes univ (W (SqRdDrop Z v)) (1/40)).card +
      (SqPrSpikes univ (W (SqRdKeep Z v)) (1/40)).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro w hw
  have h := (SqPrSpikes_mem.mp hw).2
  rw [← SqRdDrop_add_keep Z v, map_add, Pi.add_apply] at h
  rcases le_or_gt (1/40 : ℝ) |W (SqRdDrop Z v) w| with hh | hh
  · exact mem_union_left _ (SqPrSpikes_mem.mpr ⟨mem_univ _,hh⟩)
  · exact mem_union_right _ (SqPrSpikes_mem.mpr
      ⟨mem_univ _, by linarith [abs_add_le (W (SqRdDrop Z v) w) (W (SqRdKeep Z v) w)]⟩)

theorem SqRd_spike_large (hinc : SqPrInc i h k C) (hc : ∀ w j, |c w j| ≤ 1)
    (hy : h ≤ y) (hy0 : 0 ≤ y) (hk0 : 0 ≤ k) (hC : 0 ≤ C) (hu : 0 ≤ M)
    (hk : k * Fintype.card T * z ≤ y * Fintype.card A) (hyu : y*M ≤ 1/80)
    (hf : SqRdFlat (SqRdWord i c) M r P)
    (hbudget : P + 80 * C * Real.sqrt ((z:ℝ) * R) ≤ N) :
    SqRdSpike K (SqRdWord i c) Λ u E R M ε z r N := by
  intro v _ hv hsup hoff _ _ _ _ _ _ _
  obtain ⟨Z,hZ,hr⟩ := hoff
  have hk' : k * Fintype.card T * Z.card ≤ y * Fintype.card A :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hZ) (by positivity)).trans hk
  let F := SqPrSpikes univ (SqRdWord i c (SqRdKeep Z v)) (1/40)
  have he : (F.card : ℝ) ≤ 80 * C * Real.sqrt ((Z.card:ℝ) * SqPrSq v) :=
    SqRd_exceptional_count hinc hc hy hy0 hk0 hC hu hk' (fun a _ => hsup a) hyu
      (fun _ hw => (SqPrSpikes_mem.mp hw).2)
  have hz' := Nat.cast_le (α := ℝ) |>.mpr hZ
  have hs : (F.card : ℝ) ≤ 80 * C * Real.sqrt ((z:ℝ) * R) := by
    have hnn := SqPrSq_nonneg v
    exact he.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul hz' hv hnn (by positivity))) (by positivity))
  have hd := hf (SqRdDrop Z v) (fun j => (SqRdDrop_sup Z v j).trans (hsup j)) hr
  have hh := Nat.cast_le (α := ℝ) |>.mpr (SqRd_spike_split (SqRdWord i c) Z v)
  rw [Nat.cast_add] at hh
  exact hh.trans ((add_le_add hd hs).trans hbudget)

omit [Fintype T] in
theorem SqRd_drop_recover (hC : 0 ≤ C)
    (h : ∀ v ∈ K, ∀ Z : Finset A, Z.card ≤ z →
       ∑ j ∈ Z, (v j)^2 ≤ C * SqPrSq (SqRdDrop Z v))
    (hB : (1+C)*r ≤ B) :
    ∀ v ∈ K, SqRdOff z r v → SqPrSq v ≤ B := by
  intro v hv ho
  obtain ⟨Z,hZ,he⟩ := ho
  have hh := h v hv Z hZ
  have hh' : SqPrSq v = SqPrSq (SqRdDrop Z v) + ∑ j ∈ Z, (v j)^2 := by
    unfold SqPrSq
    rw [← sum_sdiff (subset_univ Z) (f := fun j => (v j)^2)]
    congr 1
    rw [← sum_sdiff (subset_univ Z) (f := fun j => (SqRdDrop Z v j)^2)]
    have hz0 : ∑ j ∈ Z, (SqRdDrop Z v j)^2 = 0 := sum_eq_zero (fun j hj => by
      simp [SqRdDrop_apply,hj])
    rw [hz0, add_zero]
    exact sum_congr rfl fun j hj => by simp [SqRdDrop_apply,(mem_sdiff.mp hj).2]
  linarith [mul_le_mul_of_nonneg_left he hC]

end



section
open Finset

variable {ι A σ : Type*} [Fintype ι] [Fintype A]
  {V₀ V : Submodule ℝ (ι → ℝ)} {K : Submodule ℝ (A → ℝ)}
  {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ}
  {R M ε E Λ u δ : ℝ} {N J : ℕ}

noncomputable def SqRdLevel (y : ι → ℝ) : ℝ :=
  ∑ i, ‖SqAnMod (y i)‖^2


def SqRdLift (V : Submodule ℝ (ι → ℝ)) (K : Submodule ℝ (A → ℝ))
    (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (R M ε : ℝ) (y : ι → ℝ) : Prop :=
  ∃ (v : A → ℝ) (b : ι → ℝ), v ∈ K ∧ SqPrSq v ≤ R ∧ (∀ j, |v j| ≤ M) ∧
    (∀ i, |b i| ≤ ε) ∧ W v + b ∈ V ∧
      ∀ i, SqAnMod (y i) = SqAnMod (W v i + b i)


def SqRdAngular (V₀ : Submodule ℝ (ι → ℝ)) (K : Submodule ℝ (A → ℝ))
    (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (L R M ε : ℝ) (N : ℕ) : Prop :=
  SqAnCover N (fun y z : {v : ι → ℝ // v ∈ V₀ ∧ SqRdLevel v ≤ L} =>
    SqRdLift V₀ K W R M ε (y.val-z.val))

def SqRdLifts (V : Submodule ℝ (ι → ℝ)) (K : Submodule ℝ (A → ℝ))
    (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (R M ε : ℝ) (x : (ι → ℤ) → ι → ℝ)
    (S : Finset (ι → ℤ)) : Prop :=
  ∃ m ∈ S, ∀ n ∈ S, SqRdLift V K W R M ε (x n - x m)

omit [Fintype A] in
theorem SqRd_level_bound {x y a b r s : ι → ℝ} (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (hx : SqRdEnergy Λ u x ≤ E) (hy : SqRdEnergy Λ u y ≤ E)
    (ha : ∀ i, SqAnMod (x i) = SqAnMod (a i + r i))
    (hb : ∀ i, SqAnMod (y i) = SqAnMod (b i + s i))
    (hrs : ∀ i, |r i - s i| ≤ ε) (he : (Fintype.card ι:ℝ) * ε^2 ≤ E) :
    SqRdLevel (a-b) ≤ 27*E := by
  have hc : ∀ i, ‖SqAnMod ((a-b) i)‖^2 ≤
      12*(SqCvH Λ u (x i)+SqCvH Λ u (y i)) + 3*ε^2 := by
    intro i
    have hh : SqAnMod (x i-y i) = SqAnMod ((a-b) i + (r i-s i)) := by
      simp only [map_sub, ha, hb, Pi.sub_apply, map_add]
      abel
    have hh' : ‖SqAnMod ((a-b) i)‖ ≤ |x i| + |y i| + ε :=
      (SqRd_mod_error hh).trans (add_le_add (abs_sub _ _) (hrs i))
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hh' 2)
    have hk : (|x i| + |y i| + ε)^2 ≤ 3*(|x i|^2+|y i|^2+ε^2) := by
      nlinarith [sq_nonneg (|x i|-|y i|),sq_nonneg (|x i|-ε),sq_nonneg (|y i|-ε)]
    rw [sq_abs, sq_abs] at hk
    linarith [SqCvH_quad hΛ hu (x i),SqCvH_quad hΛ hu (y i)]
  have hs := sum_le_sum (s := univ) (fun i _ => hc i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ] at hs
  unfold SqRdLevel
  unfold SqRdEnergy at hx hy
  linarith

omit [Fintype ι] in
theorem SqRdLift.tag {x y a b r s : ι → ℝ} (hV : V₀ ≤ V)
    (ha : ∀ i, SqAnMod (x i) = SqAnMod (a i + r i))
    (hb : ∀ i, SqAnMod (y i) = SqAnMod (b i + s i))
    (hr : r ∈ V) (hs : s ∈ V) (hrs : ∀ i, |r i - s i| ≤ ε)
    (hl : SqRdLift V₀ K W R M ε (a-b)) : SqRdLift V K W R M (2*ε) (x-y) := by
  obtain ⟨v,e,hv,hR,hM,he,hm,hc⟩ := hl
  refine ⟨v,e+(r-s),hv,hR,hM,fun i => ?_,?_,fun i => ?_⟩
  · rw [Pi.add_apply, Pi.sub_apply]
    exact (abs_add_le _ _).trans (by linarith [he i, hrs i])
  · rw [← add_assoc]
    exact V.add_mem (hV hm) (V.sub_mem hr hs)
  · have hh := hc i
    simp only [Pi.sub_apply,map_sub] at hh
    simp only [Pi.sub_apply, Pi.add_apply, map_sub, ha, hb, map_add, ← add_assoc, ← hh]
    abel

theorem SqRdTagBox.angular (hv : V₀ ≤ V) (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) (he : (Fintype.card ι:ℝ)*ε^2 ≤ E)
    (hc : SqRdAngular V₀ K W (27*E) R M ε N) (hs : S.Nonempty)
    (ht : SqRdTagBox V₀ V x ε S) : SqRdSplit S N (SqRdLifts V K W R M (2*ε) x) := by
  obtain ⟨a,r,har,hr⟩ := ht
  obtain ⟨p,hp⟩ := hs
  let Y := {v : ι → ℝ // v ∈ V₀ ∧ SqRdLevel v ≤ 27*E}
  let f (n : ↥S) : Y := ⟨a n-a p,V₀.sub_mem (har _ n.prop).1 (har _ hp).1,
    SqRd_level_bound hΛ hu (hE _ n.prop) (hE _ hp) (har _ n.prop).2.2 (har _ hp).2.2
      (hr _ n.prop _ hp) he⟩
  have hh : SqAnCover N (fun n m : ↥S => SqRdLift V₀ K W R M ε (a n - a m)) := by
    obtain ⟨c,hc'⟩ := hc
    refine ⟨c ∘ f, fun n m hnm => ?_⟩
    have hl := hc' (f n) (f m) hnm
    change SqRdLift V₀ K W R M ε (a n-a p-(a m-a p)) at hl
    rwa [sub_sub_sub_cancel_right] at hl
  refine SqRdSplit.of_cover (R := fun n m => SqRdLift V₀ K W R M ε (a n - a m)) hh ?_
  intro T hT hn hpair
  obtain ⟨m,hm⟩ := hn
  exact ⟨m,hm,fun n hnt => SqRdLift.tag hv (har _ (hT hnt)).2.2 (har _ (hT hm)).2.2
    (har _ (hT hnt)).2.1 (har _ (hT hm)).2.1 (hr _ (hT hnt) _ (hT hm)) (hpair n hnt m hm)⟩

theorem SqRdShear.angular [Fintype σ] (hs : SqRdShear V₀ V D)
    (hδ : 0 < δ) (hn : 1 ≤ J*δ) (hd : SqRdMeshBound D δ ε)
    (hΛ : 0 < Λ) (hu : 0 ≤ u) (hf : SqRdFamily V S x)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) (he : (Fintype.card ι:ℝ)*ε^2 ≤ E)
    (hc : SqRdAngular V₀ K W (27*E) R M ε N) :
    SqRdSplit S (J^Fintype.card σ * N) (SqRdLifts V K W R M (2*ε) x) :=
  (hs.split hf hδ hn hd).refine (fun _ ht hn hb =>
    hb.angular hs.1 hΛ hu (fun n h => hE n (ht h)) he hc hn)

end



section
open Finset

variable {ι A σ : Type*} [Fintype ι] [Fintype A]
  {V₀ V : Submodule ℝ (ι → ℝ)} {K : Submodule ℝ (A → ℝ)}
  {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ}
  {R M ε E Λ u δ θ τ H r A₀ P L G : ℝ} {N J B T U z : ℕ}

def SqRdPool (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (H τ : ℝ) :=
  {v : A → ℝ // SqPrSq v ≤ H ∧ SqRdRegular τ (W v)}

def SqRdPacked (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (H τ : ℝ) (z : ℕ) (r : ℝ) (N : ℕ) : Prop :=
  SqAnCover N (fun v w : SqRdPool W H τ => SqRdOff z r (v.val - w.val))

omit [Fintype ι] in
theorem SqRdOff.unscale {v : A → ℝ} {t : ℝ} (ht : 0 < t)
    (h : SqRdOff z (t^2*r) (t • v)) : SqRdOff z r v := by
  obtain ⟨Z,hZ,hv⟩ := h
  rw [map_smul, SqRdSq_smul] at hv
  exact ⟨Z,hZ,le_of_mul_le_mul_left hv (by positivity)⟩

omit [Fintype ι] in
theorem SqRdOff.weaken {v : A → ℝ} {r' : ℝ} (h : SqRdOff z r v)
    (hrr : r ≤ r') : SqRdOff z r' v := by
  obtain ⟨Z,hZ,hv⟩ := h
  exact ⟨Z,hZ,hv.trans hrr⟩

def SqRdHeight (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (M ε : ℝ) (U : ℕ) : Prop :=
  ∀ v, (∀ a, |v a| ≤ M) → ∀ i, |W v i| + ε + 1 ≤ U

omit [Fintype ι] [Fintype A] in
theorem SqRdHeight.word {T' : Type*} [Fintype T'] (i : ι → T' → A) {c : ι → T' → ℝ}
    (hc : ∀ w j, |c w j| ≤ 1) (h : Fintype.card T' * M + ε + 1 ≤ U) :
    SqRdHeight (SqRdWord i c) M ε U :=
  fun _ hv w => by linarith only [h, SqRdWord_bound i hc hv w]

omit [Fintype A] [Fintype ι] in
theorem SqRd_jump_bound {v b r s : ι → ℝ} {d : ι → ℤ}
    (hr : ∀ i, |r i| ≤ 1/2) (hs : ∀ i, |s i| ≤ 1/2) (hb : ∀ i, |b i| ≤ ε)
    (hv : ∀ i, |v i|+ε+1 ≤ U) (hd : ∀ i, r i - s i + d i = (v+b) i) :
    ∀ i, |d i| ≤ U := by
  intro i
  have he : (d i : ℝ) = v i+b i - (r i-s i) := by
    have := hd i
    rw [Pi.add_apply] at this
    linarith
  have hh : |(d i:ℝ)| ≤ U := by
    rw [he]
    apply (abs_sub _ _).trans
    linarith [abs_add_le (v i) (b i),abs_sub (r i) (s i),hr i,hs i,hb i,hv i]
  exact_mod_cast hh

theorem SqRdSpike.jump (hs : SqRdSpike K W Λ u E R M ε z r A₀)
    (hh : SqRdHeight W M ε U) (hε : ε ≤ 1/20)
    {n m : ι → ℤ} {s t b : ι → ℝ} {v : A → ℝ}
    (hn : s ∈ SqCvCell V n) (hm : t ∈ SqCvCell V m)
    (h1 : SqRdEnergy Λ u s ≤ E) (h2 : SqRdEnergy Λ u t ≤ E)
    (hK : v ∈ K) (hR : SqPrSq v ≤ R) (hM : ∀ a, |v a| ≤ M)
    (ho : SqRdOff z r v) (hb : ∀ i, |b i| ≤ ε)
    (hv : W v+b ∈ V) (hc : ∀ i, SqAnMod (s i - t i) = SqAnMod (W v i + b i)) :
    ∃ (d : ι → ℤ) (F : Finset ι), SqCvSame V n (m+d) ∧ F.card ≤ ⌊A₀⌋₊ ∧
      (∀ i, |d i| ≤ U) ∧ ∀ i ∉ F, |s i-t i+(d i:ℝ)| < 1/10 := by
  obtain ⟨d,hde,hd⟩ := SqRd_cell_jump hn hm hv hc
  refine ⟨d, SqPrSpikes univ (W v) (1/20), hde,
    Nat.le_floor (hs v hK hR hM ho s t b h1 h2 hc hb),
    SqRd_jump_bound hn.2 hm.2 hb (hh v hM) hd, fun i hi => ?_⟩
  have hi' : |W v i| < 1/20 := lt_of_not_ge (fun h => hi (SqPrSpikes_mem.mpr ⟨mem_univ _,h⟩))
  rw [hd, Pi.add_apply]
  exact (abs_add_le _ _).trans_lt (by linarith [hb i])

theorem SqRdLifts.pack (hf : SqRdFamily V S x) (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E)
    (ht : θ ≤ 2*u/Λ) (hθ : 0 < θ) (hε : ε ≤ θ)
    (hp : 800*E ≤ Fintype.card ι * (Λ*θ^2)) (hT : 0 < T) (hτ : (T:ℝ)*(2*θ) ≤ τ)
    (hH : (T:ℝ)^2*R ≤ H) (hU : SqRdHeight W (2*M) (2*ε) U) (hb : 2*ε ≤ 1/20)
    (hl : SqRdLifts V K W R M ε x S)
    (hc : SqRdPacked W H τ z ((T:ℝ)^2*r) B)
    (hs : SqRdSpike K W Λ u E (4*R) (2*M) (2*ε) z r A₀) :
    SqRdSplit S B (SqRdCluster V x ⌊A₀⌋₊ U) := by
  obtain ⟨p,hp',hl⟩ := hl
  unfold SqRdLift at hl
  choose! v b hv hR hM he hm heq using hl
  have hy : ∀ n ∈ S, SqRdRegular τ (W ((T:ℝ) • v n)) := by
    intro n hn
    rw [map_smul]
    exact SqRd_regular_pair hΛ hu hθ ht hp hτ (hE _ hn) (hE _ hp') (heq n hn)
      (fun i => (he n hn i).trans hε) hT
  let f (n : ↥S) : SqRdPool W H τ := ⟨(T:ℝ) • v n, by
    rw [SqRdSq_smul]
    exact (mul_le_mul_of_nonneg_left (hR _ n.prop) (sq_nonneg _)).trans hH, hy _ n.prop⟩
  have hcov : SqAnCover B (fun n m : ↥S => SqRdOff z r (v n-v m)) := by
    obtain ⟨c,hc'⟩ := hc
    refine ⟨c ∘ f, fun n m hnm => ?_⟩
    have hcl := hc' (f n) (f m) hnm
    change SqRdOff z ((T:ℝ)^2*r) ((T:ℝ) • v n - (T:ℝ) • v m) at hcl
    rw [← smul_sub] at hcl
    exact hcl.unscale (by exact_mod_cast hT)
  refine SqRdSplit.of_cover (R := fun n m => SqRdOff z r (v n-v m)) hcov ?_
  intro F hF _ hclose n hn m hm'
  have hnS := hF hn
  have hmS := hF hm'
  have hR' : SqPrSq (v n-v m) ≤ 4*R :=
    (SqRdSq_sub _ _).trans (by linarith [hR _ hnS,hR _ hmS])
  have hM' (j : A) : |(v n-v m) j| ≤ 2*M :=
    (abs_sub (v n j) (v m j)).trans (by linarith [hM _ hnS j,hM _ hmS j])
  have he' (i : ι) : |(b n-b m) i| ≤ 2*ε :=
    (abs_sub (b n i) (b m i)).trans (by linarith [he _ hnS i,he _ hmS i])
  refine hs.jump hU hb (hf n hnS).1 (hf m hmS).1 (hE _ hnS) (hE _ hmS)
    (K.sub_mem (hv _ hnS) (hv _ hmS)) hR' hM' (hclose n hn m hm') he' ?_ (fun i => ?_)
  · convert V.sub_mem (hm _ hnS) (hm _ hmS) using 1
    rw [map_sub]
    abel
  · have hh := congrArg₂ (·-·) (heq _ hnS i) (heq _ hmS i)
    simp only [Pi.sub_apply, map_sub, map_add] at hh
    simp only [map_sub, Pi.sub_apply, map_add]
    rw [← sub_sub_sub_cancel_right (SqAnMod (x n i)) (SqAnMod (x m i)) (SqAnMod (x p i)),hh]
    abel

theorem SqRd_middle_scale [Fintype σ] (hs : SqRdShear V₀ V D)
    (hδ : 0 < δ) (hn : 1 ≤ J*δ) (hd : SqRdMeshBound D δ ε)
    (hΛ : 0 < Λ) (hu : 0 ≤ u) (hf : SqRdFamily V S x)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) (he : (Fintype.card ι:ℝ)*ε^2 ≤ E)
    (ha : SqRdAngular V₀ K W (27*E) R M ε N)
    (ht : θ ≤ 2*u/Λ) (hθ : 0 < θ) (hε : 2*ε ≤ θ)
    (hp : 800*E ≤ Fintype.card ι * (Λ*θ^2)) (hT : 0 < T) (hτ : (T:ℝ)*(2*θ) ≤ τ)
    (hH : (T:ℝ)^2*R ≤ H) (hU : SqRdHeight W (2*M) (2*(2*ε)) U)
    (hb : 2*(2*ε) ≤ 1/20)
    (hc : SqRdPacked W H τ z ((T:ℝ)^2*r) B)
    (hp' : SqRdSpike K W Λ u E (4*R) (2*M) (2*(2*ε)) z r (A₀*E))
    (hcost : (((J^Fintype.card σ * N)*B:ℕ):ℝ) ≤ Real.exp (P*E)) :
    ∃ n : ℕ, (n:ℝ) ≤ Real.exp (P*E) ∧ SqRdSplit S n (SqRdCluster V x ⌊A₀*E⌋₊ U) := by
  refine ⟨_,hcost,(hs.angular hδ hn hd hΛ hu hf hE he ha).refine ?_⟩
  intro F hF _ hl
  exact hl.pack (hf.mono hF) hΛ hu (fun n hn' => hE n (hF hn')) ht hθ hε hp hT hτ hH hU hb hc hp'

end




section
open Finset
open scoped Classical

variable {A : Type*} {k z : ℕ}

noncomputable def SqRdLin (v : Fin k → A → ℝ) : (Fin k → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun c := ∑ j, (c j) • v j
  map_add' c d := by simp [add_smul, sum_add_distrib]
  map_smul' t c := by simp [smul_sum,smul_smul]

theorem SqRdLin_apply (v : Fin k → A → ℝ) (c : Fin k → ℝ) :
    SqRdLin v c = ∑ j, (c j) • v j := rfl

theorem SqRdLin_head (v : Fin (k+1) → A → ℝ) (c : Fin (k+1) → ℝ) :
    SqRdLin v c = c 0 • v 0 + SqRdLin (Fin.tail v) (Fin.tail c) := by
  rw [SqRdLin_apply,Fin.sum_univ_succ]
  rfl

theorem SqRdLin_cons (v : Fin (k+1) → A → ℝ) (t : ℝ) (c : Fin k → ℝ) :
    SqRdLin v (Fin.cons t c) = t • v 0 + SqRdLin (Fin.tail v) c := by
  simp [SqRdLin_head]

variable [Fintype A] {B H F r : ℝ} {Z : Finset A}

def SqRdFar (z : ℕ) (B : ℝ) : (k : ℕ) → (Fin k → A → ℝ) → Prop
  | 0, _ => True
  | k+1, v => SqRdFar z B k (Fin.tail v) ∧
      ∀ Z : Finset A, Z.card ≤ z → ∀ c : Fin k → ℝ,
        B ≤ SqPrSq (SqRdDrop Z (v 0 - SqRdLin (Fin.tail v) c))

def SqRdObstruction (P : (A → ℝ) → Prop) (z : ℕ) (B : ℝ) (k : ℕ) : Prop :=
  ∀ v : Fin k → A → ℝ, (∀ j, P (v j)) → SqRdFar z B k v → False

theorem SqRdFar.head {v : Fin (k+1) → A → ℝ} (h : SqRdFar z B (k+1) v)
    (hz : Z.card ≤ z) (t : ℝ) (c : Fin k → ℝ) :
    t^2 * B ≤ SqPrSq (SqRdDrop Z (t • v 0 + SqRdLin (Fin.tail v) c)) := by
  rw [SqRdFar] at h
  by_cases ht : t = 0
  · rw [ht, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact SqPrSq_nonneg _
  have hh := h.2 Z hz ((-t⁻¹) • c)
  have he : t • (v 0 - SqRdLin (Fin.tail v) ((-t⁻¹) • c)) =
      t • v 0 + SqRdLin (Fin.tail v) c := by
    rw [map_smul,smul_sub,smul_smul,mul_neg,mul_inv_cancel₀ ht,neg_smul,one_smul,sub_neg_eq_add]
  rw [← he,map_smul,SqRdSq_smul]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

theorem SqRdFar.coeff {v : Fin k → A → ℝ} {c : Fin k → ℝ}
    (h : SqRdFar z B k v) (hz : Z.card ≤ z) (hB : 0 < B) (hF : 1 ≤ F)
    (hFB : 2*(B+H) ≤ F*B) (hv : ∀ j, SqPrSq (v j) ≤ H)
    (hr : SqPrSq (SqRdDrop Z (SqRdLin v c)) ≤ r) (j : Fin k) :
    (c j)^2*B ≤ F^k*r := by
  induction k generalizing r with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    have hr0 := (SqPrSq_nonneg _).trans hr
    have hh := h.head hz (c 0) (Fin.tail c)
    rw [← SqRdLin_head] at hh
    have hb := hh.trans hr
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hb.trans (le_mul_of_one_le_left hr0 (one_le_pow₀ hF))
    have ht : SqPrSq (SqRdDrop Z (SqRdLin (Fin.tail v) (Fin.tail c))) ≤ F*r := by
      have he : SqRdLin (Fin.tail v) (Fin.tail c) = SqRdLin v c - c 0 • v 0 := by
        rw [SqRdLin_head]
        abel
      rw [he,map_sub,map_smul]
      apply (SqRdSq_sub _ _).trans
      rw [SqRdSq_smul]
      have hH := ((SqRdDrop_sq Z _).trans (hv 0))
      have ht' := mul_le_mul_of_nonneg_left hH (sq_nonneg (c 0))
      have hc0 := (SqPrSq_nonneg _).trans (hv 0)
      have hd : (2*(r + (c 0)^2*H))*B ≤ F*r*B := by
        linarith only [mul_le_mul_of_nonneg_right hFB hr0, mul_le_mul_of_nonneg_right hb hc0]
      exact le_trans (by linarith only [hr,ht'] : _ ≤ 2*(r + (c 0)^2*H))
        (le_of_mul_le_mul_right hd hB)
    rw [SqRdFar] at h
    rw [pow_succ F, mul_assoc]
    exact ih h.1 (fun j => hv j.succ) ht j

theorem SqRd_greedy {P : (A → ℝ) → Prop} (hob : SqRdObstruction P z B k) :
    ∃ (j : ℕ) (_ : j < k) (v : Fin j → A → ℝ), (∀ i, P (v i)) ∧ SqRdFar z B j v ∧
      ∀ x, P x → ∃ (Z : Finset A) (c : Fin j → ℝ),
        Z.card ≤ z ∧ SqPrSq (SqRdDrop Z (x-SqRdLin v c)) < B := by
  let Q (n : ℕ) := ∃ v : Fin n → A → ℝ, (∀ i, P (v i)) ∧ SqRdFar z B n v
  have hn : ¬ Q k := fun ⟨v,hv,hf⟩ => hob v hv hf
  have h0 : Q 0 := ⟨Fin.elim0,fun j => Fin.elim0 j,by simp [SqRdFar]⟩
  have hk : 0 < k := Nat.pos_of_ne_zero (fun he => hn (he.symm ▸ h0))
  let S := (range k).filter Q
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr hk,h0⟩⟩
  let j := S.max' hs
  have hj : j ∈ S := max'_mem S hs
  have hjk : j < k := mem_range.mp (mem_filter.mp hj).1
  obtain ⟨v,hv,hf⟩ := (mem_filter.mp hj).2
  refine ⟨j,hjk,v,hv,hf,fun x hx => ?_⟩
  by_contra! hbad
  let v' : Fin (j+1) → A → ℝ := Fin.cons x v
  have hq : Q (j+1) := by
    refine ⟨v',?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · simpa [v'] using hx
      · simpa [v'] using hv l
    · rw [SqRdFar]
      simp only [v', Fin.tail_cons, Fin.cons_zero]
      exact ⟨hf,fun Z hZ c => hbad Z c hZ⟩
  have hl : j+1 < k := lt_of_le_of_ne hjk (fun he => hn (he ▸ hq))
  have hle : j+1 ≤ j := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr hl,hq⟩)
  omega

end




section
open Finset
open scoped Classical

variable {A X : Type*} [Fintype A] {n : ℕ} {R p L : ℝ}

theorem SqRd_net_geom (n : ℕ) (hL : 0 < L) :
    ∑ i : Fin (n+1), Real.exp (-(i.val:ℝ)/L) ≤ 1+L := by
  let a := Real.exp (-(1:ℝ)/L)
  have ha : 0 < a := Real.exp_pos _
  have hb : a < 1 := Real.exp_lt_one_iff.mpr (by exact div_neg_of_neg_of_pos (by norm_num) hL)
  have hh : ∑ i : Fin (n+1), Real.exp (-(i.val:ℝ)/L) = ∑ i ∈ range (n+1), a^i := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [a]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hc : a * (1+L) ≤ L := by
    have hg := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/L)) hL.le
    rw [add_mul,div_mul_cancel₀ _ hL.ne',one_mul] at hg
    dsimp only [a]
    rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hg
  rw [hh]
  have hw := geom_sum_Ico_le_of_lt_one (m := 0) (n := n+1) ha.le hb
  rw [Nat.Ico_zero_eq_range, pow_zero] at hw
  exact hw.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

noncomputable def SqRdNetWords (A : Type*) [Fintype A] (n : ℕ) : Finset (A → Fin (n+1)) :=
  univ.filter (fun f => ∑ i, (f i).val ≤ n)

theorem SqRd_net_words (A : Type*) [Fintype A] (n : ℕ) (hL : 0 < L) :
    ((SqRdNetWords A n).card : ℝ) ≤ Real.exp (n/L) * (1+L)^Fintype.card A := by
  let w (a : Fin (n+1)) := Real.exp (-(a.val:ℝ)/L)
  have hc (f : A → Fin (n+1)) (hf : f ∈ SqRdNetWords A n) :
      Real.exp (-(n:ℝ)/L) ≤ ∏ i, w (f i) := by
    dsimp only [w]
    rw [← Real.exp_sum, ← sum_div, sum_neg_distrib, Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ hL.le
    exact neg_le_neg (by exact_mod_cast (mem_filter.mp hf).2)
  have hs := (SqPr_lower hc).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun f _ _ => prod_nonneg fun i _ => (Real.exp_pos _).le))
  have hs' : ∑ f : A → Fin (n+1), ∏ i : A, w (f i) = (∑ j, w j)^Fintype.card A := by
    simpa using (Fintype.prod_sum (fun (_ : A) (j : Fin (n+1)) => w j)).symm
  rw [hs',neg_div,Real.exp_neg,← div_eq_mul_inv] at hs
  rw [mul_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (hs.trans
    (pow_le_pow_left₀ (sum_nonneg (fun _ _ => (Real.exp_pos _).le))
      (SqRd_net_geom n hL) _))

theorem SqRd_floor_sq (x : ℝ) (hp : 0 < p) :
    (⌊|x|/p⌋₊ : ℝ) ≤ x^2/p^2 := by
  let n := ⌊|x|/p⌋₊
  have hn : n ≤ n^2 := by unfold n; exact Nat.le_self_pow (by decide) _
  have hb : (n:ℝ) ≤ |x|/p := Nat.floor_le (by positivity)
  have hc := (Nat.cast_le (α := ℝ)).mpr hn
  rw [Nat.cast_pow] at hc
  exact hc.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq (by rw [div_pow,sq_abs]))

theorem SqRd_floor_close (hp : 0 < p) {x y : ℝ}
    (hs : decide (0 ≤ x) = decide (0 ≤ y)) (hf : ⌊|x|/p⌋₊ = ⌊|y|/p⌋₊) :
    |x-y| ≤ p := by
  have h1 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (|x|/p))
  have h2 := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (|y|/p))
  have h3 := (le_div_iff₀ hp).mp (Nat.floor_le (show 0 ≤ |x|/p by positivity))
  have h4 := (le_div_iff₀ hp).mp (Nat.floor_le (show 0 ≤ |y|/p by positivity))
  rw [hf] at h1 h3
  have he : 0 ≤ x ↔ 0 ≤ y := by simpa using hs
  rw [abs_le]
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx] at h1 h3
    rw [abs_of_nonneg (he.mp hx)] at h1 h2 h3 h4
    constructor <;> linarith
  · have hy := not_le.mp (mt he.mpr hx)
    rw [abs_of_neg (not_le.mp hx)] at h1 h3
    rw [abs_of_neg hy] at h1 h2 h3 h4
    constructor <;> linarith

noncomputable def SqRdNetCost (d : ℕ) (R p L : ℝ) : ℕ :=
  ⌊Real.exp (R/p^2/L) * (2*(1+L))^d⌋₊

theorem SqRd_net_cost {d : ℕ} (hL : 0 < L) :
    (SqRdNetCost d R p L:ℝ) ≤ Real.exp (R/p^2/L) * (2*(1+L))^d :=
  Nat.floor_le (by positivity)

theorem SqRd_net (f : X → A → ℝ) (hR : 0 ≤ R) (hp : 0 < p) (hL : 0 < L)
    (hf : ∀ i, SqPrSq (f i) ≤ R) :
    SqAnCover (SqRdNetCost (Fintype.card A) R p L) (fun i j => ∀ a, |f i a - f j a| ≤ p) := by
  let n := ⌊R/p^2⌋₊
  let q (i : X) (a : A) := ⌊|f i a|/p⌋₊
  have hh (i : X) : ∑ a, q i a ≤ n := by
    apply Nat.le_floor
    rw [Nat.cast_sum]
    refine (sum_le_sum fun a _ => SqRd_floor_sq (f i a) hp).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (hf i) (sq_nonneg _)
  let w (i : X) (a : A) : Fin (n+1) :=
    ⟨q i a, Nat.lt_succ_of_le ((single_le_sum (f := q i) (fun a _ => Nat.zero_le _)
      (mem_univ a)).trans (hh i))⟩
  let code : X → (A → Bool) × ↥(SqRdNetWords A n) :=
    fun i => (fun a => decide (0 ≤ f i a), ⟨w i, mem_filter.mpr ⟨mem_univ _,hh i⟩⟩)
  have hc : ∀ i j, code i = code j → ∀ a, |f i a-f j a| ≤ p := by
    intro i j he a
    have hew : w i = w j := congrArg (fun c => c.2.val) he
    exact SqRd_floor_close hp (congrFun (congrArg Prod.fst he) a)
      (congrArg Fin.val (congrFun hew a))
  refine SqAnCover_mono (SqAnCover_codes code hc) ?_ (fun _ _ => id)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  apply Nat.le_floor
  push_cast
  have hn : (n:ℝ) ≤ R/p^2 := Nat.floor_le (by positivity)
  calc
    _ ≤ 2^Fintype.card A * (Real.exp (n/L) * (1+L)^Fintype.card A) :=
      mul_le_mul_of_nonneg_left (SqRd_net_words _ _ hL) (by positivity)
    _ = Real.exp (n/L) * (2*(1+L))^Fintype.card A := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

end



section
open Finset
open scoped Classical

variable {ι A X : Type*} [Fintype A] {k j J N z : ℕ} {B H F r C η p : ℝ}

theorem SqRdLin.bound {v : Fin j → A → ℝ} (hH : 0 ≤ H) (hv : ∀ a, SqPrSq (v a) ≤ H)
    {c : Fin j → ℝ} (hc : ∀ a, |c a| ≤ η) :
    SqPrSq (SqRdLin v c) ≤ (j:ℝ)^2 * (η^2 * H) := by
  rw [SqRdLin_apply]
  have hs : ∀ a, SqPrSq (c a • v a) ≤ η^2*H := by
    intro a
    rw [SqRdSq_smul]
    exact mul_le_mul_of_nonneg_left (hv a) (sq_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hc a).trans (le_abs_self _))) hH)
  have hc' := SqPr_upper (T := univ) (fun a _ => hs a)
  refine (SqRdSq_sum _ _).trans ?_
  rw [card_univ, Fintype.card_fin] at hc' ⊢
  rw [pow_two (j:ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)

theorem SqRdFar.estimate {v : Fin j → A → ℝ} (h : SqRdFar z B j v)
    (hj : j ≤ k) (hB : 0 < B) (hF : 1 ≤ F) (hFB : 2*(B+H) ≤ F*B)
    (hv : ∀ a, SqPrSq (v a) ≤ H) (hC : F^k*(2*(H+B)) ≤ C^2*B) (hC0 : 0 ≤ C)
    {x : A → ℝ} {Z : Finset A} {c : Fin j → ℝ}
    (hx : SqPrSq x ≤ H) (hZ : Z.card ≤ z)
    (he : SqPrSq (SqRdDrop Z (x-SqRdLin v c)) ≤ B) :
    ∀ a, |c a| ≤ C := by
  have hr : SqPrSq (SqRdDrop Z (SqRdLin v c)) ≤ 2*(H+B) := by
    have hh := SqRdSq_sub (SqRdDrop Z x) (SqRdDrop Z (x-SqRdLin v c))
    rw [← map_sub, sub_sub_cancel] at hh
    exact hh.trans (by linarith [(SqRdDrop_sq Z x).trans hx])
  have hH := (SqPrSq_nonneg x).trans hx
  intro a
  have hm := (h.coeff hZ hB hF hFB hv hr a).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hF hj) (by positivity)).trans hC)
  exact (sq_le_sq.mp (le_of_mul_le_mul_right hm hB)).trans_eq (abs_of_nonneg hC0)

def SqRdErrorMesh (A : Type*) [Fintype A] (B r : ℝ) (N : ℕ) : Prop :=
  SqAnCover N (fun x y : {u : A → ℝ // SqPrSq u ≤ B} => SqPrSq (x.val-y.val) ≤ r)

theorem SqRdErrorMesh.one (h : 4*B ≤ r) : SqRdErrorMesh A B r 1 := by
  refine SqAnCover_one (fun x y => (SqRdSq_sub _ _).trans ?_)
  linarith [x.prop,y.prop]

theorem SqRdErrorMesh.grid (hB : 0 < B) (hp : 0 < p) (hr : Fintype.card A * p^2 ≤ r) :
    SqRdErrorMesh A B r (SqRdNetCost (Fintype.card A) B p 1) := by
  refine SqAnCover_mono (SqRd_net (fun x : {u : A → ℝ // SqPrSq u ≤ B} => x.val)
    hB.le hp zero_lt_one (fun x => x.prop)) le_rfl ?_
  intro x y he
  refine le_trans (SqPr_upper (T := univ) (f := fun a => ((x.val-y.val) a)^2)
    (r := p^2) (fun a _ => sq_le_sq.mpr ((he a).trans (le_abs_self _)))) ?_
  rwa [card_univ]

omit [Fintype A] in
theorem SqRdDrop.union_error (Z Z' : Finset A) (x y p q : A → ℝ) :
    SqRdDrop (Z ∪ Z') (x-y) =
      SqRdDrop (Z ∪ Z') ((SqRdDrop Z (x-p) - SqRdDrop Z' (y-q)) + (p-q)) := by
  funext a
  by_cases h : a ∈ Z <;> by_cases h' : a ∈ Z' <;>
    simp [SqRdDrop_apply,h,h']
  ring

theorem SqRd_approx_pair {x y p q : A → ℝ} {Z Z' : Finset A}
    (hZ : Z.card ≤ z) (hZ' : Z'.card ≤ z)
    (he : SqPrSq (SqRdDrop Z (x-p) - SqRdDrop Z' (y-q)) ≤ r/4)
    (hp : SqPrSq (p-q) ≤ r/4) : SqRdOff (2*z) r (x-y) := by
  refine ⟨Z ∪ Z', (card_union_le _ _).trans (by omega), ?_⟩
  rw [SqRdDrop.union_error Z Z' x y p q]
  exact (SqRdDrop_sq _ _).trans ((SqRdSq_add _ _).trans (by linarith))

theorem SqRd_pack {P : (A → ℝ) → Prop} (hob : SqRdObstruction P z B k)
    (hH : 0 ≤ H) (hball : ∀ x, P x → SqPrSq x ≤ H)
    (hB : 0 < B) (hF : 1 ≤ F) (hFB : 2*(B+H) ≤ F*B)
    (hC : F^k*(2*(H+B)) ≤ C^2*B) (hC0 : 0 ≤ C)
    (hη : 0 < η) (hJ : 2*C < J*η)
    (hr : (k:ℝ)^2 * (η^2*H) ≤ r/4) (hm : SqRdErrorMesh A B (r/4) N) :
    SqAnCover (J^k * N) (fun x y : {u // P u} => SqRdOff (2*z) r (x.val-y.val)) := by
  obtain ⟨j,hj,v,hv,hf,hcov⟩ := SqRd_greedy hob
  have hvb (i : Fin j) := hball _ (hv i)
  choose Z c hZ he using fun x : {u // P u} => hcov x.val x.prop
  have hc (x : {u // P u}) := hf.estimate hj.le hB hF hFB hvb hC hC0
    (hball _ x.prop) (hZ x) (he x).le
  have hcc : SqAnCover (J^j) (fun x y : {u // P u} => ∀ a, |c x a-c y a| ≤ η) := by
    have hh := SqAnCover_vector (r := fun a x y => |c x a-c y a| ≤ η) (fun a =>
      SqAnCover_interval (fun x => c x a) (a := -C) hη (n := J) (fun x =>
        ⟨(abs_le.mp (hc x a)).1, by linarith [(abs_le.mp (hc x a)).2]⟩))
    rwa [Fintype.card_fin] at hh
  let e (x : {u // P u}) : {u : A → ℝ // SqPrSq u ≤ B} :=
    ⟨SqRdDrop (Z x) (x.val - SqRdLin v (c x)),(he x).le⟩
  have hj0 : 0 < J := Nat.pos_of_ne_zero (fun he' => by
    rw [he',Nat.cast_zero,zero_mul] at hJ
    linarith)
  refine SqAnCover_mono (SqAnCover_prod hcc (SqAnCover_pull hm e))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hj0 hj.le)) ?_
  intro x y hh
  refine SqRd_approx_pair (hZ x) (hZ y) hh.2 ?_
  rw [← map_sub]
  exact (SqRdLin.bound hH hvb hh.1).trans
    ((mul_le_mul_of_nonneg_right (by gcongr : (j:ℝ)^2 ≤ (k:ℝ)^2) (by positivity)).trans hr)

variable [Fintype ι] {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {τ : ℝ}

def SqRdBlocked (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (H τ : ℝ) (z : ℕ) (B : ℝ) (k : ℕ) :=
  SqRdObstruction (fun x => SqPrSq x ≤ H ∧ SqRdRegular τ (W x)) z B k

theorem SqRdBlocked.packed (hob : SqRdBlocked W H τ z B k)
    (hH : 0 ≤ H) (hB : 0 < B) (hF : 1 ≤ F) (hFB : 2*(B+H) ≤ F*B)
    (hC : F^k*(2*(H+B)) ≤ C^2*B) (hC0 : 0 ≤ C)
    (hη : 0 < η) (hJ : 2*C < J*η)
    (hr : (k:ℝ)^2 * (η^2*H) ≤ r/4) (hm : SqRdErrorMesh A B (r/4) N) :
    SqRdPacked W H τ (2*z) r (J^k*N) :=
  SqRd_pack hob hH (fun _ hx => hx.1) hB hF hFB hC hC0 hη hJ hr hm

end



section
open Finset

variable {A : Type*} [Fintype A] [Nonempty A] {d T : ℕ} {B P E b r p : ℝ}

theorem SqRd_net_cost_one (d : ℕ) (B p : ℝ) :
    (SqRdNetCost d B p 1 : ℝ) ≤ Real.exp (B/p^2 + 3*d) := by
  have hh := SqRd_net_cost (d := d) (R := B) (p := p) (L := 1) zero_lt_one
  rw [div_one] at hh
  have he : (2:ℝ)*(1+1) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  rw [Real.exp_add,mul_comm 3,Real.exp_nat_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he _) (Real.exp_pos _).le)

theorem SqRd_mesh_ineq (hB : 0 < B) (hb : 0 < b) (hd : 0 < d)
    (ht : 0 < T) (hpe : 16*B ≤ (T:ℝ)^2*(P*E)) (hr : (T:ℝ)^2*b < 16*B)
    (he : p^2 = (T:ℝ)^2*b/(4*d)) :
    B/p^2 + 3*d ≤ (4*d*P/b)*E := by
  have ht' : 0 < (T:ℝ)^2 := by positivity
  have hpe' : b ≤ P*E := le_of_mul_le_mul_left (hr.le.trans hpe) ht'
  have h1 : B/p^2 ≤ d*P/b*E := by
    rw [he, div_div_eq_mul_div, div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hb]
    have hm := mul_le_mul_of_nonneg_right hpe (show 0 ≤ (d:ℝ)*b by positivity)
    linarith only [hm,show 0 ≤ B*d*b by positivity]
  have h2 : (d:ℝ) ≤ d*P/b*E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hpe' (Nat.cast_nonneg (α := ℝ) d)]
  rw [show (4:ℝ)*d*P/b*E = 4*(d*P/b*E) by ring]
  linarith

theorem SqRd_error_price (hB : 0 < B) (hb : 0 < b) (ht : 0 < T)
    (hpe : 16*B ≤ (T:ℝ)^2*(P*E)) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    ∃ N : ℕ, (N:ℝ) ≤ Real.exp ((4*Fintype.card A*P/b)*E) ∧
      SqRdErrorMesh A B ((T:ℝ)^2 * min (P*E) b / 4) N := by
  rcases le_or_gt (16*B) ((T:ℝ)^2*b) with h | h
  · have hh : 16*B ≤ (T:ℝ)^2 * min (P*E) b := by
      rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
      exact le_min hpe h
    exact ⟨1,by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr (by positivity),
      SqRdErrorMesh.one (by linarith)⟩
  · have hpb : b ≤ P*E := le_of_mul_le_mul_left (h.le.trans hpe) (by positivity)
    rw [min_eq_right hpb]
    let p := Real.sqrt ((T:ℝ)^2*b/(4*Fintype.card A))
    have hp : 0 < p := by unfold p; positivity
    have he : p^2 = (T:ℝ)^2*b/(4*Fintype.card A) := Real.sq_sqrt (by positivity)
    refine ⟨_,(SqRd_net_cost_one _ _ _).trans (Real.exp_le_exp.mpr
      (SqRd_mesh_ineq hB hb (Fintype.card_pos) ht hpe h he)),SqRdErrorMesh.grid hB hp ?_⟩
    rw [he]
    apply le_of_eq
    have hne : (Fintype.card A:ℝ) ≠ 0 := by positivity
    field_simp

theorem SqRd_radius_lower (hb : 0 < b) (hcap : b ≤ 16*B) (ht : 0 < T)
    (hpe : 16*B ≤ (T:ℝ)^2*(P*E)) :
    b ≤ (T:ℝ)^2*min (P*E) b := by
  rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
  refine le_min (hcap.trans hpe) (le_mul_of_one_le_left hb.le ?_)
  exact one_le_pow₀ (by exact_mod_cast ht : (1:ℝ) ≤ T)

theorem SqRd_cover_price {j k J K N M d : ℕ} {L w : ℝ}
    (hL : L ≤ E)
    (hfix : (((J^j * K^k : ℕ)) : ℝ) ≤ Real.exp (L/2))
    (hN : (N:ℝ) ≤ Real.exp (E/2)) (hM : (M:ℝ) ≤ Real.exp ((4*d*P/b)*E))
    (hw : 1+4*d*P/b ≤ w) (hE : 0 ≤ E) :
    (((J^j*N)*(K^k*M) : ℕ):ℝ) ≤ Real.exp (w*E) := by
  rw [show J^j*N*(K^k*M) = J^j*K^k*N*M by ring,Nat.cast_mul,Nat.cast_mul]
  apply le_trans (mul_le_mul (mul_le_mul hfix hN (by positivity) (by positivity)) hM
    (by positivity) (by positivity))
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [hL,mul_le_mul_of_nonneg_right hw hE]

end




section
open Finset

structure SqRdPlan where
  low : ℝ
  high : ℝ
  slope : ℝ
  rate : ℝ
  jump : ℕ
  window : ℝ
  norm : ℝ
  sup : ℝ
  error : ℝ
  diameter : ℝ
  cap : ℝ
  threshold : ℝ
  length : ℕ
  omitCount : ℕ
  ball : ℝ
  separation : ℝ
  factor : ℝ
  coeff : ℝ
  step : ℝ
  grid : ℕ
  tagStep : ℝ
  tagGrid : ℕ


structure SqRdValid (p : SqRdPlan) (Λ u : ℝ) (m d r : ℕ) : Prop where
  low : 1 ≤ p.low
  high : p.high ≤ p.window
  slope : 0 ≤ p.slope
  gain : 128000000*p.window ≤ m*Λ
  cut : Λ^2*p.high ≤ 160000*u^2*p.window
  eps : 640000*p.error^2*p.window ≤ p.low
  epsSq : m*p.error^2 ≤ p.low
  small : 2*(2*p.error) ≤ 1/20
  norm : 0 ≤ p.norm
  normBound : p.norm*p.window ≤ p.ball
  ball : 0 ≤ p.ball
  separation : 0 < p.separation
  diameter : 0 ≤ p.diameter
  base : 64*p.separation ≤ p.window*p.diameter
  cap : 0 < p.cap
  capBound : p.cap ≤ 16*p.separation
  factor : 1 ≤ p.factor
  bound : 2*(p.separation+p.ball) ≤ p.factor*p.separation
  coeff : 0 ≤ p.coeff
  coeffBound : p.factor^p.length*(2*(p.ball+p.separation)) ≤ p.coeff^2*p.separation
  step : 0 < p.step
  grid : 2*p.coeff < p.grid*p.step
  approx : (p.length:ℝ)^2 * (p.step^2*p.ball) ≤ p.cap/4
  tagStep : 0 < p.tagStep
  tagGrid : 1 ≤ p.tagGrid*p.tagStep
  cost : ((p.tagGrid^r * p.grid^p.length : ℕ):ℝ) ≤ Real.exp (p.low/2)
  rate : 1 + 4*d*p.diameter/p.cap ≤ p.rate

variable {ι A σ : Type*} [Fintype ι] [Fintype A] [Nonempty A] [Fintype σ]
  {V₀ V : Submodule ℝ (ι → ℝ)} {K : Submodule ℝ (A → ℝ)}
  {W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)} {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {p : SqRdPlan} {Λ u : ℝ}



def SqRdAngles (p : SqRdPlan) (V₀ : Submodule ℝ (ι → ℝ))
    (K : Submodule ℝ (A → ℝ)) (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ E, p.low < E → E < p.high → ∃ N : ℕ, (N:ℝ) ≤ Real.exp (E/2) ∧
    SqRdAngular V₀ K W (27*E) (p.norm*E) p.sup p.error N

def SqRdSpikes (p : SqRdPlan) (K : Submodule ℝ (A → ℝ))
    (W : (A → ℝ) →ₗ[ℝ] (ι → ℝ)) (Λ u : ℝ) : Prop :=
  ∀ E, p.low < E → E < p.high →
    SqRdSpike K W Λ u E (4*(p.norm*E)) (2*p.sup) (2*(2*p.error)) (2*p.omitCount)
      (min (p.diameter*E) p.cap) (p.slope*E)

theorem SqRd_middle (hΛ : 0 < Λ) (hu : 0 ≤ u)
    (h : SqRdValid p Λ u (Fintype.card ι) (Fintype.card A) (Fintype.card σ))
    (hs : SqRdShear V₀ V D) (hd : SqRdMeshBound D p.tagStep p.error)
    (hu' : SqRdHeight W (2*p.sup) (2*(2*p.error)) p.jump)
    (ha : SqRdAngles p V₀ K W)
    (hb : SqRdBlocked W p.ball (1/200) p.omitCount p.separation p.length)
    (hsp : SqRdSpikes p K W Λ u) :
    SqRdMiddle V Λ u p.low p.high p.slope p.rate p.jump := by
  intro E hL hG S x hf hE
  have hpos : 0 < E := lt_of_le_of_lt (zero_le_one.trans h.low) hL
  obtain ⟨T,θ,hT,hθ,ht,hε,hp,hτ,hH,hB⟩ :=
    SqRd_scale hΛ hu (zero_lt_one.trans_le h.low) hL.le hG.le h.high h.gain h.eps h.cut
      h.norm h.normBound h.diameter h.base
  obtain ⟨N,hN,hc⟩ := ha E hL hG
  obtain ⟨M,hM,hm⟩ := SqRd_error_price (A := A) h.separation h.cap hT hB h.diameter hpos.le
  have hr := SqRd_radius_lower h.cap h.capBound hT hB
  have hr' := h.approx.trans (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 4))
  have pack := hb.packed h.ball h.separation h.factor h.bound h.coeffBound h.coeff
    h.step h.grid hr' hm
  exact SqRd_middle_scale hs h.tagStep h.tagGrid hd hΛ hu hf hE (h.epsSq.trans hL.le)
    hc ht hθ hε hp hT hτ hH hu' h.small pack (hsp E hL hG)
    (SqRd_cover_price hL.le h.cost hN hM h.rate hpos.le)

end





section
open Finset
open scoped Classical

variable {A : Type*} [Fintype A] {k z : ℕ} {Z : Finset A} {B D L : ℝ}

noncomputable def SqRdGaussian (v : Fin k → A → ℝ) (Z : Finset A) (D : ℝ) (x : A → ℝ) :=
  ∑ b : Fin k → Option Bool, (∏ j, SqPrMass (b j)) *
    Real.exp (-D * SqPrSq (SqRdDrop Z (x + SqRdLin v (fun j => SqPrFreq (b j)))))

theorem SqRdGaussian_head (v : Fin (k+1) → A → ℝ) (Z : Finset A) (D : ℝ) (x : A → ℝ) :
    SqRdGaussian v Z D x = ∑ b, SqPrMass b *
      SqRdGaussian (Fin.tail v) Z D (x + SqPrFreq b • v 0) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => Option Bool)
  unfold SqRdGaussian
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Fin.prod_univ_succ, SqRdLin_head]
  change ((SqPrMass ((Fin.cons b c : Fin (k+1) → Option Bool) 0) * ∏ j : Fin k, SqPrMass ((Fin.cons b c : Fin (k+1) → Option Bool) j.succ)) *
     Real.exp (-D * SqPrSq (SqRdDrop Z (x +
       (SqPrFreq ((Fin.cons b c : Fin (k+1) → Option Bool) 0) • v 0 +
        SqRdLin (Fin.tail v) (fun j => SqPrFreq ((Fin.cons b c : Fin (k+1) → Option Bool) j.succ))))))) = _
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, add_assoc]

theorem SqRd_separate_freq (a b : Option Bool) (hne : a ≠ b) :
    1 ≤ (SqPrFreq a - SqPrFreq b)^2 := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> norm_num [SqPrFreq] at *

theorem SqRdFar.branches {v : Fin (k+1) → A → ℝ}
    (h : SqRdFar z B (k+1) v) (hz : Z.card ≤ z) (hB : 0 ≤ B)
    (x : A → ℝ) (hL : ∀ c, L ≤ SqPrSq (SqRdDrop Z (x+SqRdLin v c))) :
    ∃ a : Option Bool, ∀ b, b ≠ a → ∀ c, L+B/4 ≤
      SqPrSq (SqRdDrop Z (x + SqPrFreq b • v 0 + SqRdLin (Fin.tail v) c)) := by
  let f (b : Option Bool) (c : Fin k → ℝ) := x + SqPrFreq b • v 0 + SqRdLin (Fin.tail v) c
  by_cases ht : ∀ a c, L+B/4 ≤ SqPrSq (SqRdDrop Z (f a c))
  · exact ⟨none, fun b _ c => ht b c⟩
  push Not at ht
  obtain ⟨a,c,ha⟩ := ht
  refine ⟨a, fun b hb d => ?_⟩
  have he : SqRdDrop Z (f b d) - SqRdDrop Z (f a c) =
      SqRdDrop Z ((SqPrFreq b - SqPrFreq a) • v 0 + SqRdLin (Fin.tail v) (d-c)) := by
    rw [← map_sub,sub_smul,map_sub (SqRdLin (Fin.tail v))]
    congr 1
    unfold f
    abel
  have hdis : B ≤ SqPrSq (SqRdDrop Z (f b d) - SqRdDrop Z (f a c)) := by
    rw [he]
    exact (le_mul_of_one_le_left hB (SqRd_separate_freq b a hb)).trans (h.head hz _ _)
  let α : Fin (k+1) → ℝ := Fin.cons (SqPrFreq b) d
  let β : Fin (k+1) → ℝ := Fin.cons (SqPrFreq a) c
  have hmid : (2:ℝ)⁻¹ • (SqRdDrop Z (f b d) + SqRdDrop Z (f a c)) =
      SqRdDrop Z (x+SqRdLin v ((2:ℝ)⁻¹ • (α+β))) := by
    rw [← map_add, ← map_smul, map_smul (SqRdLin v), map_add (SqRdLin v)]
    dsimp only [α,β,f]
    rw [SqRdLin_cons, SqRdLin_cons]
    congr 1
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hpar := SqRdSq_para (SqRdDrop Z (f b d)) (SqRdDrop Z (f a c))
  rw [hmid] at hpar
  change L+B/4 ≤ SqPrSq (SqRdDrop Z (f b d))
  linarith only [hpar,hdis,ha,hL ((2:ℝ)⁻¹ • (α+β))]

theorem SqRdMass_bound {f : Option Bool → ℝ} {a : Option Bool} {s : ℝ} (hs : 0 ≤ s)
    (ha : f a ≤ s) (hb : ∀ b, b ≠ a → f b ≤ s/10) :
    ∑ b, SqPrMass b * f b ≤ 21/10*s := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  norm_num [SqPrMass]
  rcases a with _|(_|_)
  · linarith [hb (some true) (by decide),hb (some false) (by decide)]
  · linarith [hb none (by decide),hb (some true) (by decide)]
  · linarith [hb none (by decide),hb (some false) (by decide)]

theorem SqRdFar.gaussian {v : Fin k → A → ℝ}
    (h : SqRdFar z B k v) (hz : Z.card ≤ z) (hB : 0 ≤ B) (hD : 0 ≤ D) (hDB : 36 ≤ D*B)
    (x : A → ℝ) (hL : ∀ c, L ≤ SqPrSq (SqRdDrop Z (x+SqRdLin v c))) :
    SqRdGaussian v Z D x ≤ (21/10)^k * Real.exp (-D*L) := by
  induction k generalizing L x with
  | zero =>
    have hh := hL 0
    simp only [map_zero,add_zero] at hh
    simp [SqRdGaussian, SqRdLin_apply]
    exact mul_le_mul_of_nonneg_left hh hD
  | succ k ih =>
    obtain ⟨a,ha⟩ := h.branches hz hB x hL
    rw [SqRdFar] at h
    rw [SqRdGaussian_head, pow_succ', mul_assoc]
    refine SqRdMass_bound (a := a) (by positivity) ?_ (fun b hb => ?_)
    · refine ih h.1 _ (fun c => ?_)
      simpa only [SqRdLin_cons,add_assoc] using hL (Fin.cons (SqPrFreq a) c)
    · apply (ih h.1 _ (ha b hb)).trans
      have hh : Real.exp (-D*(B/4)) ≤ 1/10 := by
        rw [neg_mul, Real.exp_neg, inv_eq_one_div, one_div_le_one_div (by positivity) (by norm_num)]
        linarith [Real.add_one_le_exp (D*(B/4))]
      rw [mul_add, Real.exp_add, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem SqRdFar.gaussian_zero {v : Fin k → A → ℝ}
    (h : SqRdFar z B k v) (hz : Z.card ≤ z) (hB : 0 ≤ B) (hD : 0 ≤ D) (hDB : 36 ≤ D*B) :
    ∑ b : Fin k → Option Bool, (∏ j, SqPrMass (b j)) *
      Real.exp (-D * SqPrSq (SqRdDrop Z (SqRdLin v (fun j => SqPrFreq (b j))))) ≤
        (21/10)^k := by
  have hh := h.gaussian (L := 0) hz hB hD hDB 0 (fun _ => SqPrSq_nonneg _)
  simpa only [SqRdGaussian, zero_add,mul_zero,Real.exp_zero,mul_one] using hh

end




section
open Finset
open scoped BigOperators Classical

variable {A T Ω : Type*} [Fintype A] {k z : ℕ} {B H a : ℝ} {Z : Finset A}

theorem SqRd_clip {v : Fin k → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ H) (ha : 0 < a)
    (hz : k*H ≤ z*a^2) :
    ∃ Z : Finset A, Z.card ≤ z ∧ ∀ i ∉ Z, ∀ j, |v j i| ≤ a := by
  let Z := univ.filter (fun i => ∃ j, a < |v j i|)
  have hh (i : A) (hi : i ∈ Z) : a^2 ≤ ∑ j, (v j i)^2 := by
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact (sq_le_sq.mpr ((abs_of_pos ha).trans_le hj.le)).trans
      (single_le_sum (f := fun j => (v j i)^2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have hs := (SqPr_lower hh).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))
  rw [sum_comm] at hs
  have hc := SqPr_upper (T := univ) (fun j _ => hv j)
  rw [card_univ, Fintype.card_fin] at hc
  have hcard : (Z.card : ℝ) ≤ z := le_of_mul_le_mul_right (hs.trans (hc.trans hz)) (by positivity)
  exact ⟨Z,by exact_mod_cast hcard,fun i hi j => le_of_not_gt
    (fun hg => hi (mem_filter.mpr ⟨mem_univ _,j,hg⟩))⟩

omit [Fintype A] in
theorem SqRd_combo_flat {v : Fin k → A → ℝ} (hv : ∀ i ∉ Z, ∀ j, |v j i| ≤ a)
    (ha : 8*(k*a) ≤ 1) (b : Fin k → Option Bool) (i : A) (hi : i ∉ Z) :
    |2*Real.pi * SqRdLin v (fun j => SqPrFreq (b j)) i| ≤ 1 := by
  have hh (j : Fin k) : |SqPrFreq (b j) * v j i| ≤ a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (SqPrFreq_abs _)).trans (hv i hi j)
  have he : |SqRdLin v (fun j => SqPrFreq (b j)) i| ≤ k*a := by
    simp only [SqRdLin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans (by
      simpa only [card_univ, Fintype.card_fin] using SqPr_upper (T := univ) (fun j _ => hh j))
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
  exact (mul_le_mul (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8) he (abs_nonneg _)
    (by norm_num)).trans ha

variable [Fintype T] [DecidableEq T] [Fintype Ω] [Nonempty Ω] [Nonempty A]

noncomputable def SqRdDecay (q d : ℕ) := q * (2*Real.pi)^2 / (64*(d:ℝ))

theorem SqRd_decay {c : Ω → ℝ} (hc : SqPrLaw c) (x : A → ℝ) (Z : Finset A)
    (hx : ∀ i ∉ Z, |2*Real.pi*x i| ≤ 1) :
    (𝔼 g : T → A × Ω, Real.cos (2*Real.pi * SqPrWord c g x)) ≤
      Real.exp (-SqRdDecay (Fintype.card T) (Fintype.card A) * SqPrSq (SqRdDrop Z x)) := by
  let f (p : A × Ω) := SqPrPhase (c p.2 * (2*Real.pi * x p.1))
  let G := univ \ Z
  have he (g : T → A × Ω) :
      SqPrPhase (2*Real.pi * SqPrWord c g x) = ∏ j, f (g j) := by
    rw [SqPrWord,mul_sum,SqPrPhase_sum]
    exact prod_congr rfl fun j _ => congrArg SqPrPhase (mul_left_comm _ _ _)
  simp_rw [← SqPrPhase_re]
  rw [← Complex.re_expect]
  apply (Complex.re_le_norm _).trans
  simp_rw [he]
  rw [SqPrExpect_pi_pow univ f,card_univ,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (SqPr_one_gap hc (fun i => 2*Real.pi*x i) G (fun i hi => hx i (mem_sdiff.mp hi).2)) _).trans ?_
  have hsq : SqPrSq (SqRdDrop Z x) = ∑ i ∈ G, x i ^ 2 := by
    rw [SqPrSq, ← sum_sdiff (subset_univ Z)]
    have hz0 : ∑ j ∈ Z, (SqRdDrop Z x j)^2 = 0 := sum_eq_zero
      (fun j hj => by simp [SqRdDrop_apply,hj])
    rw [hz0,add_zero]
    exact sum_congr rfl fun i hi => by simp [SqRdDrop_apply,(mem_sdiff.mp hi).2]
  rw [← Real.exp_nat_mul, hsq]
  apply le_of_eq
  congr 1
  simp only [SqRdDecay, mul_pow, ← mul_sum]
  ring

omit [Fintype A] [Nonempty A] [DecidableEq T] [Fintype Ω] [Nonempty Ω] in
theorem SqRd_freq_eval (c : Ω → ℝ) (v : Fin k → A → ℝ) (b : Fin k → Option Bool)
    (g : T → A × Ω) :
    (∑ j, SqPrFreq (b j) * (200*Real.pi * SqPrWord c g (v j)/100)) =
      2*Real.pi * SqPrWord c g (SqRdLin v (fun j => SqPrFreq (b j))) := by
  simp only [SqPrWord, SqRdLin_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_sum, sum_div]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

noncomputable def SqRdKernel (c : Ω → ℝ) (v : Fin k → A → ℝ) (g : T → A × Ω) :=
  SqPrKernel (fun j => 200*Real.pi * SqPrWord c g (v j))

theorem SqRd_periodic {c : Ω → ℝ} (hc : SqPrLaw c)
    {v : Fin k → A → ℝ} (hv : ∀ j, SqPrSq (v j) ≤ H) (hf : SqRdFar z B k v)
    (ha : 0 < a) (hz : k*H ≤ z*a^2) (ha' : 8*(k*a) ≤ 1)
    (hB : 0 ≤ B) (hDB : 36 ≤ SqRdDecay (Fintype.card T) (Fintype.card A)*B) :
    (𝔼 g : T → A × Ω, SqRdKernel c v g) ≤ (21/10)^k := by
  obtain ⟨Z,hZ,hsmall⟩ := SqRd_clip hv ha hz
  have hD : 0 ≤ SqRdDecay (Fintype.card T) (Fintype.card A) := by
    unfold SqRdDecay
    positivity
  apply le_trans _ (hf.gaussian_zero hZ hB hD hDB)
  simp only [SqRdKernel, SqPrKernel_expand, SqRd_freq_eval]
  rw [expect_sum_comm]
  exact sum_le_sum fun b _ => by
    rw [← mul_expect]
    exact mul_le_mul_of_nonneg_left (SqRd_decay hc _ Z (SqRd_combo_flat hsmall ha' b))
      (prod_nonneg fun _ _ => SqPrMass_pos _)

end



section
open Finset
open scoped BigOperators Classical

variable {ι T Ω A : Type*} {k z : ℕ} {a B H τ : ℝ}

def SqRdMeets (S : Finset ι) (τ : ℝ) (v : ι → ℝ) : Prop :=
  100 * (S.filter (fun i => τ ≤ ‖SqAnMod (v i)‖)).card ≤ S.card

theorem SqRdMeets.lower {S : Finset ι} {v : ι → ℝ} (h : SqRdMeets S (1/100) v) :
    (29/10:ℝ)^S.card ≤ ∏ i ∈ S, (2 + Real.cos (200*Real.pi * v i / 100)) := by
  let f (i : ι) := (1:ℝ)/100 + if 1/100 ≤ ‖SqAnMod (v i)‖ then 2 else 0
  have hh (i : ι) : 3 * Real.exp (-(f i)) ≤ 2 + Real.cos (200*Real.pi * v i / 100) := by
    by_cases hi : 1/100 ≤ ‖SqAnMod (v i)‖
    · have h1 : 3 ≤ Real.exp (f i) := by
        apply le_trans _ (Real.add_one_le_exp _)
        simp only [f,ite_eq_left hi]
        norm_num
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact ((div_le_one (Real.exp_pos _)).mpr h1).trans
        (by linarith [Real.neg_one_le_cos (200*Real.pi * v i / 100)])
    · let r := SqAnCenter (SqAnMod (v i))
      have hr : |r| ≤ 1/100 := (SqAnCenter_abs _).trans_le (le_of_not_ge hi)
      obtain ⟨n,hn⟩ := SqRd_mod_int (r := v i) (s := r) (SqAnCenter_mod _).symm
      have hcos : Real.cos (200*Real.pi * v i / 100) = Real.cos (2*Real.pi*r) := by
        rw [hn,show 200*Real.pi * (r + (n:ℝ)) / 100 =
          2*Real.pi*r + n*(2*Real.pi) by ring,Real.cos_add_int_mul_two_pi]
      have hle : |2*Real.pi*r| ≤ 1/10 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
        exact (mul_le_mul (by linarith [Real.pi_lt_four] : 2*Real.pi ≤ 8) hr
          (abs_nonneg _) (by norm_num)).trans (by norm_num)
      rw [hcos]
      refine le_trans ?_ (SqPr_kernel_lower _)
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
      simp only [f,ite_eq_right hi,add_zero]
      have ht := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs] at ht
      linarith
  have hcard : (100:ℝ) * (S.filter (fun i => 1/100 ≤ ‖SqAnMod (v i)‖)).card ≤ S.card := by
    unfold SqRdMeets at h
    exact_mod_cast h
  have hsum : ∑ i ∈ S, f i ≤ (S.card:ℝ)/30 := by
    simp only [f,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hlow : (29:ℝ)/10 ≤ 3 * Real.exp (-(1/30)) := by
    linarith [Real.add_one_le_exp (-(1/30))]
  apply le_trans _ (prod_le_prod₀ (s := S) (fun i _ => by positivity) (fun i _ => hh i))
  rw [prod_mul_distrib,prod_const,← Real.exp_sum,sum_neg_distrib]
  refine (pow_le_pow_left₀ (by norm_num) hlow S.card).trans ?_
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem SqRdMeets.move {S : Finset ι} {v w : ι → ℝ} {a b : ℝ}
    (h : SqRdMeets S a v) (hw : ∀ i ∈ S, |w i-v i| ≤ b-a) : SqRdMeets S b w := by
  unfold SqRdMeets at *
  apply le_trans _ h
  refine Nat.mul_le_mul_left _ (card_le_card (fun i hi => ?_))
  obtain ⟨hs,hb⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hs, ?_⟩
  have he := (SqAnMod_norm (w i - v i)).trans (hw i hs)
  rw [map_sub] at he
  linarith [norm_sub_norm_le (SqAnMod (w i)) (SqAnMod (v i))]

variable [Fintype T]

theorem SqRd_empirical (c : Ω → ℝ) (v : Fin k → A → ℝ) (g : ι → T → A × Ω)
    (S : Finset ι) (h : ∀ j, SqRdMeets S (1/100) (fun i => SqPrWord c (g i) (v j))) :
    (29/10:ℝ)^(k*S.card) ≤ ∏ i ∈ S, SqRdKernel c v (g i) := by
  unfold SqRdKernel SqPrKernel
  rw [prod_comm,pow_mul']
  conv_lhs => rw [← Fintype.card_fin k,← card_univ,← prod_const]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun j _ => (h j).lower)

variable [Fintype A] [Nonempty A] [Fintype Ω] [Nonempty Ω]
  [DecidableEq T] [Fintype ι] [DecidableEq ι]

theorem SqRd_small_ball {c : Ω → ℝ} (hc : SqPrLaw c) {v : Fin k → A → ℝ}
    (hv : ∀ j, SqPrSq (v j) ≤ H) (hf : SqRdFar z B k v)
    (ha : 0 < a) (hz : k*H ≤ z*a^2) (ha' : 8*(k*a) ≤ 1)
    (hB : 0 ≤ B) (hDB : 36 ≤ SqRdDecay (Fintype.card T) (Fintype.card A)*B)
    (S : Finset ι) :
    SqPrProb (fun g : ι → T → A × Ω =>
      ∀ j, SqRdMeets S (1/100) (fun i => SqPrWord c (g i) (v j))) ≤
        Real.exp (-(k * (S.card:ℝ))/4) := by
  let f (g : ι → T → A × Ω) := ∏ i ∈ S, SqRdKernel c v (g i)
  have he : (𝔼 g, f g) ≤ (21/10)^(k*S.card) := by
    unfold f
    rw [SqPrExpect_pi_pow S (SqRdKernel c v),pow_mul]
    exact pow_le_pow_left₀ (expect_nonneg (fun _ _ => SqPrKernel_nonneg _))
      (SqRd_periodic hc hv hf ha hz ha' hB hDB) _
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (29/10)^(k*S.card) by positivity)
  refine (SqPrProb_markov f (fun g => prod_nonneg fun _ _ => SqPrKernel_nonneg _)
    (fun g => SqRd_empirical c v g S)).trans (he.trans ?_)
  have h : (21/10:ℝ) ≤ Real.exp (-(1/4)) * (29/10) := by
    linarith [Real.add_one_le_exp (-(1/4))]
  have hh := pow_le_pow_left₀ (by norm_num) h (k*S.card)
  rw [mul_pow,← Real.exp_nat_mul,Nat.cast_mul] at hh
  rwa [show -(k*(S.card:ℝ))/4 = (k:ℝ)*S.card * (-(1/4)) by ring]

end
