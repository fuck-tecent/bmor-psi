import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part011

section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S T R : Finset ι}
  {b : SqTgParams} {p : SqTgPlan}

structure SqTgChosen (b : SqTgParams) (p : SqTgPlan) (A : E →ₗ[ℝ] (Γ →+ ℝ))
    (u : ι → Γ) (R S : Finset ι) (n : Fin r → ι → ℤ) (v : Fin r → E) : Prop where
  few : r < p.cap
  thin : SqTgThin R S (p.cap*p.per)
  independent : SqTgIndependent A u S n (p.radius r)
  residual : SqTgResidual A u S n v (p.residual r)
  usable : SqTgUsable (SqTgAdj A v) (SqTgRows u n) S (p.radius r)
    b.cutoff (p.score r) p.gap
  closed : SqTgClosed A u S n (p.radius r) b.tolerance



def SqTgStage (p : SqTgPlan) (A : E →ₗ[ℝ] (Γ →+ ℝ))
    (u : ι → Γ) (R : Finset ι) (r : ℕ) : Prop :=
  ∃ (S : Finset ι) (n : Fin r → ι → ℤ) (v : Fin r → E),
    SqTgThin R S (r*p.per) ∧ SqTgResidual A u S n v (p.residual r) ∧
    SqTgIndependent A u S n (SqTgCost p r + p.radius r)

lemma SqTgStage_zero (p : SqTgPlan) (A : E →ₗ[ℝ] (Γ →+ ℝ))
    (u : ι → Γ) (R : Finset ι) : SqTgStage p A u R 0 :=
  ⟨R, Fin.elim0, Fin.elim0, SqTgThin_refl _ _, fun j => Fin.elim0 j,
    fun _ _ _ _ _ j => Fin.elim0 j⟩

lemma SqTgStage_step [FiniteDimensional ℝ E] (h : SqTgValid b p)
    (hi : SqTgInputs b A u R) (hr : r < p.cap)
    (hstage : SqTgStage p A u R r) :
    (∃ (T : Finset ι) (n : Fin r → ι → ℤ) (v : Fin r → E),
      SqTgChosen b p A u R T n v) ∨ SqTgStage p A u R (r+1) := by
  obtain ⟨S, n, v, hs, hd, hind⟩ := hstage
  obtain ⟨T, ht, hu⟩ := SqTgPlan_prune h hi hr hs hd
  have hd' := SqTgResidual_mono hd ht.1 le_rfl
  have hi' : SqTgIndependent A u T n (p.radius r) :=
    SqTgIndependent_mono hind ht le_rfl
  have hper := h.per r hr
  have hT : SqTgThin R T ((r+1)*p.per) :=
    SqTgThin_mono (SqTgThin_trans hs ht) (by rw [Nat.succ_mul]; omega)
  rcases SqTgInsert hu.1 hi' hd' (h.mono r hr) (h.growth r hr) with hc|ha
  · exact Or.inl ⟨T,n,v,hr,SqTgThin_mono hT (Nat.mul_le_mul_right _ hr),
      hi',hd',hu,hc⟩
  · obtain ⟨n',v',hI,hV⟩ := ha
    exact Or.inr ⟨T,n',v',hT,hV,fun U hU => hI U (SqTgThin_mono hU (h.next r hr))⟩


theorem SqTgSelect [FiniteDimensional ℝ E] (h : SqTgValid b p)
    (hi : SqTgInputs b A u R) :
    ∃ (r : ℕ) (S : Finset ι) (n : Fin r → ι → ℤ) (v : Fin r → E),
      SqTgChosen b p A u R S n v := by
  by_contra hn
  have hall (j : ℕ) (hj : j ≤ p.cap) : SqTgStage p A u R j := by
    induction j with
    | zero => exact SqTgStage_zero p A u R
    | succ j ih =>
      have hlt : j < p.cap := hj
      exact (SqTgStage_step h hi hlt (ih hlt.le)).resolve_left fun he => hn ⟨j,he⟩
  obtain ⟨S,n,v,hs,hd,hI⟩ := hall p.cap le_rfl
  exact SqTgPlan_collision h hi hs hd
    (fun T ht => hI T (SqTgThin_mono ht (Nat.le_add_left _ _)))

theorem SqTgChosen_tiny (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b p A u R S n v) :
    SqTgTiny (SqTgAdj A v) (SqTgRows u n) S p.colors p.tiny p.small :=
  SqTgTiny_tags (hi.tiny S (SqTgThin_mono q.thin h.total)) q.residual
    h.mesh (h.colors r q.few) (h.meshCost r q.few) h.small (h.liftCost r q.few)

theorem SqTgChosen_local (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b p A u R S n v) :
    SqTgLocal (SqTgEval (SqTgAdj A v) (SqTgRows u n)) S (p.radius r)
      (SqTgLocalBound b p r) :=
  SqTgLocal_tags (SqTgLocal_mono hi.gram q.thin.1 (SqTgValid_radius h q.few))
    q.residual (h.residual r q.few.le) h.base

theorem SqTgChosen_deloc (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b p A u R S n v) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hsmall : (p.radius r:ℝ)*p.score r ≤ ξ)
    (hhigh : SqTgLocalBound b p r ≤ ξ*b.cutoff) (x : SqTgDual E r) :
    SqTgDeloc S (p.radius r) (2*ξ) (SqTgEval (SqTgAdj A v) (SqTgRows u n) x) :=
  SqTgUsable_deloc q.usable h.gap (h.score _ q.few).le (SqTgChosen_local h hi q)
    hξ hsmall hhigh x

end




section
open Finset

noncomputable def SqCvClip (Λ u x : ℝ) : ℝ := max (-u) (min u (Λ*x))

noncomputable def SqCvB (Λ u x : ℝ) : ℝ :=
  SqCvClip Λ u x * x - (SqCvClip Λ u x)^2 / (2*Λ)

noncomputable def SqCvH (Λ u x : ℝ) : ℝ := x^2/4 + SqCvB Λ u x

variable {Λ u x y r s d : ℝ}

theorem SqCvClip_bound (Λ : ℝ) (hu : 0 ≤ u) (x : ℝ) : |SqCvClip Λ u x| ≤ u :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem SqCvClip_normal (Λ : ℝ) (x : ℝ) {b : ℝ} (hb : |b| ≤ u) :
    (b - SqCvClip Λ u x) * (Λ*x - SqCvClip Λ u x) ≤ 0 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hb
  unfold SqCvClip
  rcases le_total (Λ*x) (-u) with h | h
  · rw [min_eq_right (by linarith : Λ*x ≤ u), max_eq_left h]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr h)
  · rcases le_total u (Λ*x) with h' | h'
    · rw [min_eq_left h', max_eq_right (hl.trans hr)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_nonneg.mpr h')
    · rw [min_eq_right h', max_eq_right h]
      simp

theorem SqCvB_max (hΛ : 0 < Λ) (x : ℝ) {b : ℝ} (hb : |b| ≤ u) :
    b*x - b^2/(2*Λ) ≤ SqCvB Λ u x := by
  unfold SqCvB
  have hn := SqCvClip_normal Λ x hb
  field_simp
  nlinarith [sq_nonneg (b - SqCvClip Λ u x)]

theorem SqCvH_quad (hΛ : 0 < Λ) (hu : 0 ≤ u) (x : ℝ) :
    x^2/4 ≤ SqCvH Λ u x := by
  simpa [SqCvH] using add_le_add_right
    (SqCvB_max hΛ x (b := 0) (by simpa using hu)) (x^2/4)

theorem SqCvH_nonneg (hΛ : 0 < Λ) (hu : 0 ≤ u) (x : ℝ) :
    0 ≤ SqCvH Λ u x := by
  exact le_trans (by positivity) (SqCvH_quad hΛ hu x)

theorem SqCvH_small (hΛ : 0 < Λ) (hx : |x| ≤ u / Λ) :
    SqCvH Λ u x = x^2/4 + Λ*x^2/2 := by
  have h : |Λ*x| ≤ u := by
    rw [abs_mul, abs_of_pos hΛ, mul_comm]
    exact (le_div_iff₀ hΛ).mp hx
  obtain ⟨hl, hr⟩ := abs_le.mp h
  unfold SqCvH SqCvB SqCvClip
  rw [min_eq_right hr, max_eq_right hl]
  field_simp
  ring

theorem SqCvH_even (Λ : ℝ) (hu : 0 ≤ u) (x : ℝ) : SqCvH Λ u (-x) = SqCvH Λ u x := by
  have hc : SqCvClip Λ u (-x) = -SqCvClip Λ u x := by
    unfold SqCvClip
    rw [mul_neg]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  unfold SqCvH SqCvB
  rw [hc]
  ring

theorem SqCvH_mono_abs (hΛ : 0 < Λ) (hu : 0 ≤ u) (hx : |x| ≤ |y|) :
    SqCvH Λ u x ≤ SqCvH Λ u y := by
  have ha (z : ℝ) : SqCvH Λ u |z| = SqCvH Λ u z := by
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, SqCvH_even Λ hu]
  rw [← ha x, ← ha y]
  have hb : 0 ≤ SqCvClip Λ u |x| := le_max_of_le_right (le_min hu (by positivity))
  have hs := SqCvB_max hΛ |y| (SqCvClip_bound Λ hu |x|)
  unfold SqCvH
  apply add_le_add
  · gcongr
  · apply le_trans _ hs
    unfold SqCvB
    gcongr

theorem SqCvH_pair (hΛ : 0 < Λ) (hu : 0 ≤ u) (hd : |d| ≤ |r - s|) :
    2 * SqCvH Λ u (d/2) ≤ SqCvH Λ u r + SqCvH Λ u s := by
  have hmid : 2 * SqCvH Λ u ((r-s)/2) ≤ SqCvH Λ u r + SqCvH Λ u s := by
    let b := SqCvClip Λ u ((r-s)/2)
    have hb : |b| ≤ u := SqCvClip_bound _ hu _
    have hr := SqCvB_max hΛ r hb
    have hs := SqCvB_max hΛ s (b := -b) (by simpa using hb)
    rw [neg_sq] at hs
    change 2 * (((r-s)/2)^2/4 + (b * ((r-s)/2) - b^2/(2*Λ))) ≤
      r^2/4 + SqCvB Λ u r + (s^2/4 + SqCvB Λ u s)
    nlinarith [sq_nonneg (r+s)]
  exact le_trans (mul_le_mul_of_nonneg_left (SqCvH_mono_abs hΛ hu
    (by rw [abs_div, abs_div]; gcongr)) (by norm_num)) hmid

theorem SqCvH_pair_small (hΛ : 0 < Λ) (hu : 0 ≤ u) (hd : |d| ≤ |r-s|)
    (hsmall : |d| ≤ 2*u/Λ) :
    Λ*d^2/4 ≤ SqCvH Λ u r + SqCvH Λ u s := by
  rw [mul_div_assoc] at hsmall
  have hb := SqCvH_pair hΛ hu hd
  rw [SqCvH_small hΛ (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)] at hb
  linarith [sq_nonneg d]

theorem SqCvH_continuous (Λ u : ℝ) : Continuous (SqCvH Λ u) := by
  unfold SqCvH SqCvB SqCvClip
  fun_prop

variable {ι κ : Type*}

noncomputable def SqCvEval [Fintype κ] (v : ι → κ → ℤ) : (κ → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun θ i := ∑ j, (v i j : ℝ) * θ j
  map_add' θ φ := by
    ext i
    simp [mul_add, sum_add_distrib]
  map_smul' t θ := by
    ext i
    simp [mul_sum, mul_left_comm]

noncomputable def SqCvSpace [Fintype κ] (v : ι → κ → ℤ) : Submodule ℝ (ι → ℝ) :=
  LinearMap.range (SqCvEval v)

def SqCvCell (V : Submodule ℝ (ι → ℝ)) (n : ι → ℤ) : Set (ι → ℝ) :=
  {x | (fun i => x i + (n i : ℝ)) ∈ V ∧ ∀ i, |x i| ≤ 1/2}

def SqCvSame (V : Submodule ℝ (ι → ℝ)) (n m : ι → ℤ) : Prop :=
  (fun i => (n i : ℝ) - (m i : ℝ)) ∈ V


def SqCvCover (V : Submodule ℝ (ι → ℝ)) (S : Finset (ι → ℤ)) : Prop :=
  ∀ n : ι → ℤ, (∃ x ∈ V, ∀ i, |x i - (n i : ℝ)| < 1/2) →
    SqCvSame V n 0 ∨ ∃ m ∈ S, SqCvSame V n m



def SqCvTest [Fintype ι] (V : Submodule ℝ (ι → ℝ)) (Λ u : ℝ) (h : ℕ)
    (S : Finset (ι → ℤ)) (E : (ι → ℤ) → ℝ) : Prop :=
  SqCvCover V S ∧
  (∀ n ∈ S, ∀ x ∈ SqCvCell V n, E n ≤ ∑ i, SqCvH Λ u (x i)) ∧
  ∑ n ∈ S, Real.exp (-(h : ℝ) * E n) < 1

end



section
open Finset

variable {ι X : Type*} [Fintype ι]


def SqTgSparse (V : Submodule ℝ (ι → ℝ)) (f : ℕ) (B : ℝ) : Prop :=
  ∀ (n : ι → ℤ) (y : ι → ℝ), y ∈ V →
    SqTgEnergy univ (fun i => y i - (n i : ℝ)) ≤ B →
    ∃ e : ι → ℤ, SqCvSame V n e ∧ (univ.filter fun i => e i ≠ 0).card ≤ f


def SqTgSplit (V : Submodule ℝ (ι → ℝ)) (hi : X → ι → ℝ) (cost : X → ℝ)
    (c θ : ℝ) : Prop :=
  ∀ y ∈ V, ∃ p : X, SqTgEnergy univ (hi p) ≤ SqTgEnergy univ y ∧
    c*cost p ≤ SqTgEnergy univ y ∧
    ∀ i, (y i - hi p i)^2 ≤ θ * SqTgEnergy univ y




def SqTgCross (main off : X → ι → ℝ) (cost : X → ℝ) (c Λ L A : ℝ) : Prop :=
  ∀ (p : X) (E : ℝ), 0 < E → E ≤ L → Λ*(c*cost p) ≤ 5/2*E →
    Λ * SqTgEnergy univ (fun i => main p i + off p i) ≤ 4*E →
    ((univ.filter fun i => 1/20 ≤ |main p i|).card : ℝ) ≤ A*E

variable {Λ u L A c θ : ℝ} {f : ℕ} {V : Submodule ℝ (ι → ℝ)}
  {hi main off : X → ι → ℝ} {cost : X → ℝ}

theorem SqTgRound_low
    (hΛ : 0 < Λ) (hu : 0 < u) (hθ : 0 ≤ θ)
    (hcut : 5*L ≤ (f : ℝ)*(u/Λ)^2) (hpoint : θ*(5*L) ≤ (1/12 : ℝ)^2)
    (hs : SqTgSparse V f (4*L))
    (hr : ∀ y ∈ V, SqTgDeloc univ f (1/100) y)
    (hsp : SqTgSplit V hi cost c θ)
    (hb : ∀ p : X, c*cost p ≤ 5*L →
      (∀ i, |hi p i - main p i| ≤ 1/12) ∧
      SqTgEnergy univ (fun i => main p i + off p i - hi p i) ≤ c*cost p/25)
    (hP : SqTgCross main off cost c Λ L A)
    {n : ι → ℤ} {x : ι → ℝ} {E : ℝ}
    (hx : x ∈ SqCvCell V n) (he : ∑ i, SqCvH Λ u (x i) = E) (hL : E ≤ L) :
    ∃ e : ι → ℤ, SqCvSame V n e ∧
      ((univ.filter fun i => e i ≠ 0).card : ℝ) ≤ A*E ∧
      (∑ i, (e i : ℝ)^2) ≤ 20*L := by
  obtain ⟨hxv, hxc⟩ := hx
  have hw := SqCvH_quad hΛ hu.le
  have hxe := SqTgEnergy_weak he.le hw
  obtain ⟨e, hne, hf⟩ := hs n _ hxv (by
    simpa using hxe.trans (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 4)))
  let y (i : ι) := x i + (e i : ℝ)
  have hy : y ∈ V := by
    have hh := V.sub_mem hxv hne
    convert hh using 1
    ext i
    simp [y]
    ring
  have hxy : ∀ i ∈ (univ : Finset ι), x i = y i - (e i : ℝ) := fun i _ =>
    (add_sub_cancel_right _ _).symm
  obtain ⟨hcy, hce⟩ := SqTgCell_basic he.le hw hxy hf (hr _ hy)
  refine ⟨e, hne, ?_, hce.trans (by linarith)⟩
  rcases lt_or_ge 0 E with hE|hE
  · have hs' (t : ℝ) (ht : |t| ≤ u/Λ) : Λ*t^2/2 ≤ SqCvH Λ u t := by
      rw [SqCvH_small hΛ ht]
      linarith [sq_nonneg t]
    have hcy' := SqTgCell_strong he.le hw hs' hΛ (div_pos hu hΛ)
      (show 5*E ≤ (f:ℝ)*(u/Λ)^2 by linarith) hxy hf (hr _ hy)
    obtain ⟨p, hp, hc, hp'⟩ := hsp _ hy
    have hyL := hcy.trans (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 5))
    obtain ⟨hpb, hpd⟩ := hb p (hc.trans hyL)
    refine SqTgCell_count hxy (fun i _ => hxc i) (z := main p) ?_ ?_
    · intro i _
      have hlea := (hp' i).trans ((mul_le_mul_of_nonneg_left hyL hθ).trans hpoint)
      have hsmall : |y i - hi p i| ≤ 1/12 := by
        rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/12), sq_abs]
        exact hlea
      linarith [abs_sub_le (y i) (hi p i) (main p i), hpb i]
    · have hLc := (mul_le_mul_of_nonneg_left hc hΛ.le).trans hcy'
      apply hP p E hE hL hLc
      have hδ := mul_le_mul_of_nonneg_left hpd hΛ.le
      have hsm := SqTgCell_perturb hΛ ((mul_le_mul_of_nonneg_left hp hΛ.le).trans hcy')
        (d := fun i => main p i + off p i - hi p i) (by linarith)
      simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right] using hsm
  · have hzero : E = 0 := by linarith [SqTgEnergy_nonneg univ x]
    have hempty : (univ.filter fun i => e i ≠ 0) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hei := (mem_filter.mp hi).2
      have hsq := SqTgEnergy_sq (mem_univ i) (fun j => (e j : ℝ))
      have hne' : (e i : ℝ) ≠ 0 := by exact_mod_cast hei
      linarith [sq_pos_of_ne_zero hne']
    simp [hempty, hzero]

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r f : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}
  {B c θ τ ξ : ℝ} {b : SqTgParams} {p : SqTgPlan}

lemma SqTgEnergy_attach (S : Finset ι) (x : ι → ℝ) :
    SqTgEnergy univ (fun i : S => x i) = SqTgEnergy S x := by
  unfold SqTgEnergy
  rw [← sum_attach S]
  rfl

lemma SqTgCount_attach (S : Finset ι) (P : ι → Prop) [DecidablePred P] :
    (univ.filter fun i : S => P i).card = (S.filter P).card := by
  rw [univ_eq_attach, filter_attach P S, card_map, card_attach]

lemma SqTgDeloc_attach {y : ι → ℝ} (h : SqTgDeloc S f ξ y) :
    SqTgDeloc univ f ξ (fun i : S => y i) := by
  intro F _ hf
  let e : (↥S) ↪ ι := Function.Embedding.subtype (· ∈ S)
  have he : F.map e ⊆ S := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact j.property
  have hh := h _ he (by simpa using hf)
  rw [SqTgEnergy_attach]
  unfold SqTgEnergy at hh
  rw [sum_map] at hh
  exact hh

noncomputable def SqTgOn (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι) :
    E →ₗ[ℝ] (S → ℝ) := SqTgEval A (fun i : S => u i)

noncomputable def SqTgSpace (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι) :
    Submodule ℝ (S → ℝ) := LinearMap.range (SqTgOn A u S)

lemma SqTgOn_apply (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (x : E) (i : S) : SqTgOn A u S x i = A x (u i) := rfl

lemma SqTgOn_energy (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι) (x : E) :
    SqTgEnergy univ (SqTgOn A u S x) = SqTgEnergy S (SqTgEval A u x) :=
  SqTgEnergy_attach S (SqTgEval A u x)

lemma SqTgSpace_iff {y : S → ℝ} :
    y ∈ SqTgSpace A u S ↔ ∃ x : E, ∀ i : S, y i = A x (u i) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x, fun _ => rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, funext fun i => (hx i).symm⟩

lemma SqTgSpace_tags {y : S → ℝ} :
    y ∈ SqTgSpace (SqTgAdj A v) (SqTgRows u n) S ↔
      ∃ (x : E) (z : Fin r → ℝ), ∀ i : S, y i = SqTgForm A u n x z i := by
  rw [SqTgSpace_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.fst - ∑ j, w.snd j • v j, (fun j => w.snd j), fun i => ?_⟩
    exact (hw i).trans (SqTgUnshear A v w _)
  · rintro ⟨x,z,he⟩
    refine ⟨SqTgPair (x + ∑ j, z j • v j) z, fun i => ?_⟩
    exact (he i).trans (SqTgShear A v x z (SqTgRows u n i)).symm

theorem SqTgClosed_attach (v : Fin r → E) (h : SqTgClosed A u S n f B) :
    SqTgSparse (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) f B := by
  classical
  intro a y hy he
  obtain ⟨x,z,hz⟩ := SqTgSpace_tags.mp hy
  let a' (i : ι) := if hi : i ∈ S then a ⟨i,hi⟩ else 0
  have hnear : SqTgNear A u S n a' B := by
    refine ⟨x,z,?_⟩
    rw [← SqTgEnergy_attach]
    refine le_trans (le_of_eq (SqTgEnergy_congr ?_)) he
    intro i _
    simp [hz i, a', i.property]
  obtain ⟨e, x', z', hf, hs⟩ := h a' hnear
  refine ⟨fun i : S => e i, SqTgSpace_tags.mpr ⟨x',z',?_⟩, ?_⟩
  · intro i
    simpa [a',i.property] using hs i i.property
  · exact (SqTgCount_attach S (fun i => e i ≠ 0)).le.trans hf

theorem SqTgUsable_attach (h : SqTgUsable A u S f c θ τ)
    (ht : 0 < τ) (hθ : 0 ≤ θ) :
    SqTgSplit (SqTgSpace A u S) (SqTgOn A u S) (fun x => ‖x‖^2) c θ := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hp,hc,hy⟩ := SqTgUsable_split h ht hθ x
  refine ⟨y,?_,?_,?_⟩
  · rw [SqTgOn_energy, SqTgOn_energy]
    exact hp
  · rw [SqTgOn_energy]
    exact hc
  · intro i
    rw [SqTgOn_energy]
    exact hy _ i.property

theorem SqTgChosen_round (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b p A u R S n v)
    (hsmall : (p.radius r:ℝ)*p.score r ≤ 1/200)
    (hhigh : SqTgLocalBound b p r ≤ (1/200)*b.cutoff) :
    let V := SqTgSpace (SqTgAdj A v) (SqTgRows u n) S
    SqTgSparse V (p.radius r) b.tolerance ∧
    (∀ y ∈ V, SqTgDeloc univ (p.radius r) (1/100) y) ∧
    SqTgSplit V (SqTgOn (SqTgAdj A v) (SqTgRows u n) S) (fun x => ‖x‖^2)
      b.cutoff (p.score r) := by
  refine ⟨SqTgClosed_attach v q.closed, ?_,
    SqTgUsable_attach q.usable h.gap (h.score _ q.few).le⟩
  rintro _ ⟨x,rfl⟩
  have hh := SqTgDeloc_attach (SqTgChosen_deloc h hi q (by norm_num) hsmall hhigh x)
  norm_num at hh
  exact hh

end



section
open Filter
variable {α K δ Λ w H : ℝ} {a d t C z r : ℕ} {b : SqTgParams} {p : SqTgPlan}

structure SqTgLowBudget (b : SqTgParams) (p : SqTgPlan) (H Λ w : ℝ) : Prop where
  cutoff : 0 < b.cutoff
  tolerance : b.tolerance = 4*H
  main : 16*(5*H) ≤ b.cutoff*(1/24:ℝ)^2
  small : ∀ r, r < p.cap → (p.radius r:ℝ)*p.score r ≤ 1/200
  high : ∀ r, r < p.cap → SqTgLocalBound b p r ≤ (1/200)*b.cutoff
  cut : ∀ r, r < p.cap → 5*H ≤ (p.radius r:ℝ)*(w/Λ)^2
  point : ∀ r, r < p.cap → p.score r*(5*H) ≤ (1/12:ℝ)^2
  tag : ∀ r, r < p.cap → (r:ℝ)*p.residual r * (5*H) ≤ b.cutoff*(1/24:ℝ)^2

lemma SqTgScale_min_radius (ha : 1 ≤ a) (d r : ℕ) :
    (a:ℝ)^3 ≤ (SqTgRad a d r:ℝ) := by
  exact_mod_cast (Nat.pow_le_pow_right ha (show 3 ≤ 400*(d+1) by omega)).trans
    (SqTgRad_lo ha d r)

lemma SqTgScale_score (ha : 0 < a) (d r : ℕ) :
    (SqTgRad a d r:ℝ)*(1/((a:ℝ)*SqTgRad a d r)) = 1/(a:ℝ) := by
  have hf : 0 < SqTgRad a d r := SqTgRad_pos ha d r
  field_simp

lemma SqTgScale_tagCost (h : SqTgScaleInput b t a d C) (hr : r ≤ d) :
    (r:ℝ)*(SqTgGrowth d ^ r * b.tolerance) ≤ (a:ℝ)^2 := by
  rw [pow_two]
  exact mul_le_mul (Nat.cast_le.mpr (hr.trans h.cap)) (SqTgScale_residual h hr)
    (SqTgScale_residual_nonneg h _) (Nat.cast_nonneg _)

lemma SqTgScale_point (ha : (10000:ℝ) ≤ a) (hH : 5*H ≤ 2*a)
    {f : ℝ} (hf : (a:ℝ)^3 ≤ f) :
    1/((a:ℝ)*f)*(5*H) ≤ (1/12:ℝ)^2 := by
  have hp : (0:ℝ) < a := by linarith
  have h1 : (1:ℝ) ≤ a := by linarith
  have hh : (a:ℝ) ≤ f := by
    simpa using (pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)).trans hf
  have hf' := hp.trans_le hh
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  refine hH.trans ?_
  rw [mul_left_comm, mul_comm 2 (a:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) hp.le

lemma SqTgScale_tag_small (ha : (10000:ℝ) ≤ a) (hH : 5*H ≤ 2*a)
    (hH' : 0 ≤ H) (hc : (a:ℝ)^4 ≤ b.cutoff) {y : ℝ} (hy : y ≤ (a:ℝ)^2) :
    y*(5*H) ≤ b.cutoff*(1/24:ℝ)^2 := by
  have hh : (a:ℝ)^2*(2*a) ≤ (a:ℝ)^4*(1/24:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show (1152:ℝ) ≤ a by linarith)
      (by positivity : 0 ≤ (a:ℝ)^3)]
  exact (mul_le_mul hy hH (by positivity) (sq_nonneg _)).trans
    (hh.trans (mul_le_mul_of_nonneg_right hc (by positivity)))

theorem SqTgScale_low (h : SqTgScaleInput b t a d C) (hc : (a:ℝ)^4 ≤ b.cutoff)
    (hg : b.localBound ≤ b.cutoff/1000) (htol : b.tolerance = 4*H)
    (hw : 1 ≤ (a:ℝ)*(w/Λ)^2) :
    SqTgLowBudget b (SqTgSchedule b t a d C) H Λ w := by
  have ha := h.scale
  have hp : 0 < a := by omega
  have ha' : (10000:ℝ) ≤ a := by exact_mod_cast ha
  have hc' : 0 < b.cutoff := lt_of_lt_of_le (by positivity) hc
  have h1 : (1:ℝ) ≤ a := by linarith
  have hH' : 0 ≤ H := by linarith only [h.cells,htol]
  have hH : 5*H ≤ 2*a := by
    have hh := SqTgScale_residual h (Nat.zero_le d)
    rw [pow_zero, one_mul] at hh
    linarith
  refine ⟨hc',htol,SqTgScale_tag_small ha' hH hH' hc (by nlinarith),?_,?_,?_,?_,?_⟩
  · intro j _
    dsimp only [SqTgSchedule]
    rw [SqTgScale_score hp]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · intro j hj
    have h2 : (a:ℝ)^2*1000 ≤ b.cutoff := by
      refine le_trans ?_ hc
      rw [show (a:ℝ)^4 = (a:ℝ)^2*(a:ℝ)^2 by ring]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    change j < d at hj
    dsimp only [SqTgLocalBound, SqTgSchedule]
    linarith only [SqTgScale_tagCost h hj.le,hg,h2,h.cutoff]
  · intro j _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (SqTgScale_min_radius hp d j)
      (sq_nonneg (w/Λ)))
    rw [pow_succ (a:ℝ) 2, mul_assoc]
    exact hH.trans ((show 2*(a:ℝ) ≤ (a:ℝ)^2 by nlinarith).trans
      (le_mul_of_one_le_right (sq_nonneg _) hw))
  · exact fun j _ => SqTgScale_point ha' hH (SqTgScale_min_radius hp d j)
  · exact fun j hj => SqTgScale_tag_small ha' hH hH' hc (SqTgScale_tagCost h hj.le)

lemma SqTgScale_mesh (h : SqTgScaleInput b t a d C) (hr : r ≤ d) :
    (r:ℝ)*Real.sqrt (SqTgGrowth d ^ r * b.tolerance)*(1/(t:ℝ)^220) ≤ 1/(t:ℝ)^218 := by
  have ha := h.scale
  have hat := h.order
  have ht : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ht' : (0:ℝ) < t := by linarith
  have h1 : (r:ℝ) ≤ t := Nat.cast_le.mpr ((hr.trans h.cap).trans hat)
  have h2 : Real.sqrt (SqTgGrowth d ^ r * b.tolerance) ≤ (t:ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨ht'.le, (SqTgScale_residual h hr).trans
      ((Nat.cast_le.mpr hat).trans (by nlinarith))⟩
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Real.sqrt_nonneg _) ht'.le)
    (by positivity : 0 ≤ 1/(t:ℝ)^220)).trans ?_
  rw [← pow_two, show (t:ℝ)^220 = (t:ℝ)^2*(t:ℝ)^218 from pow_add (t:ℝ) 2 218]
  field_simp
  exact le_rfl

lemma SqTgScale_cutoff (hα : α ≤ 1) (ht : 1 ≤ t) (ha : 10000 ≤ SqTgScale α d t)
    (hδ : 0 < δ) (hg : 1 ≤ δ*(SqTgScale α d t:ℝ)) (hc : δ*t ≤ b.cutoff) :
    (SqTgScale α d t:ℝ)^4 ≤ b.cutoff := by
  have hp : 0 < SqTgScale α d t := by omega
  have h5 : (SqTgScale α d t:ℝ)^5 ≤ (t:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right hp (show 5 ≤ 10000*(d+1) by omega)).trans
      ((SqTgScale_bounds ha).1.trans (SqTgQ_le hα ht))
  refine (le_mul_of_one_le_left (by positivity : 0 ≤ (SqTgScale α d t:ℝ)^4) hg).trans ?_
  rw [mul_assoc, ← pow_succ']
  exact (mul_le_mul_of_nonneg_left h5 hδ.le).trans hc

theorem SqTgLow_eventually (hα : 0 < α) (hα' : α ≤ 1) (K : ℝ) (z : ℕ)
    (hd : (11000:ℝ)*C < 40*α*d) (hδ : 0 < δ) (hΛ : 0 < Λ) (hw : 0 < w) :
    ∀ᶠ t : ℕ in atTop, ∀ b : SqTgParams, SqTgCampaign b α K C z t →
      δ*t ≤ b.cutoff → b.localBound ≤ b.cutoff/1000 →
      ∀ H : ℝ, b.tolerance = 4*H →
      SqTgLowBudget b (SqTgSchedule b t (SqTgScale α d t) d C) H Λ w := by
  filter_upwards [SqTgScale_eventually hα hα' K z hd, eventually_ge_atTop (1:ℕ),
    (SqTgScale_real hα d).eventually_ge_atTop (1/δ),
    (SqTgScale_real hα d).eventually_ge_atTop (1/(w/Λ)^2)] with t h ht hg hW
  intro b hb hc hl H hH
  exact SqTgScale_low (h b hb) (SqTgScale_cutoff hα' ht (h b hb).scale hδ
    ((div_le_iff₀' hδ).mp hg) hc) hl hH ((div_le_iff₀ (by positivity)).mp hW)

end




section
open Filter Finset
variable {α K δ ξ : ℝ} {a d t C z r : ℕ} {b : SqTgParams}

noncomputable def SqTgRatio (b : SqTgParams) (a : ℕ) : ℝ :=
  1/(a:ℝ)+2*(b.localBound+(a:ℝ)^2)/b.cutoff

lemma SqTgRatio_small (h : SqTgScaleInput b t a d C) (r : ℕ) :
    (SqTgRad a d r:ℝ)*(SqTgSchedule b t a d C).score r ≤ SqTgRatio b a := by
  have ha := h.scale
  have hg := h.gram
  have hc := h.cutoff
  dsimp only [SqTgSchedule,SqTgRatio]
  rw [SqTgScale_score (by omega)]
  exact le_add_of_nonneg_right (by positivity)

lemma SqTgRatio_high (h : SqTgScaleInput b t a d C) (hc : 0 < b.cutoff) (hr : r ≤ d) :
    SqTgLocalBound b (SqTgSchedule b t a d C) r ≤ SqTgRatio b a * b.cutoff := by
  dsimp only [SqTgLocalBound,SqTgSchedule,SqTgRatio]
  rw [add_mul, div_mul_cancel₀ _ hc.ne']
  exact (mul_le_mul_of_nonneg_left (add_le_add_right (SqTgScale_tagCost h hr)
    b.localBound) (by norm_num : (0:ℝ) ≤ 2)).trans (le_add_of_nonneg_left (by positivity))

lemma SqTgRatio_nonneg (h : SqTgScaleInput b t a d C) : 0 ≤ SqTgRatio b a := by
  have hg := h.gram
  have hc := h.cutoff
  unfold SqTgRatio
  positivity

lemma SqTgRatio_bound (ha : 1 ≤ a) (hc : (a:ℝ)^4 ≤ b.cutoff) :
    SqTgRatio b a ≤ 3/(a:ℝ)+2*(b.localBound/b.cutoff) := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  have hc' : 0 < b.cutoff := lt_of_lt_of_le (by positivity) hc
  have hh : (a:ℝ)^2/b.cutoff ≤ 1/(a:ℝ) := by
    rw [div_le_div_iff₀ hc' hp, one_mul, ← pow_succ]
    exact (pow_le_pow_right₀ ha' (by decide : 2+1 ≤ 4)).trans hc
  unfold SqTgRatio
  rw [mul_div_assoc, add_div,show 3/(a:ℝ) = 3*(1/(a:ℝ)) by ring]
  linarith only [hh]

theorem SqTgRatio_tendsto (hα : 0 < α) (hα' : α ≤ 1) (d : ℕ)
    (b : ℕ → SqTgParams) (hδ : 0 < δ)
    (hc : ∀ᶠ t : ℕ in atTop, δ*t ≤ (b t).cutoff)
    (hg : ∀ᶠ t : ℕ in atTop, 0 ≤ (b t).localBound)
    (hl : Tendsto (fun t : ℕ => (b t).localBound/t) atTop (nhds 0)) :
    Tendsto (fun t => SqTgRatio (b t) (SqTgScale α d t)) atTop (nhds 0) := by
  have hl' : Tendsto (fun t => 3/(SqTgScale α d t:ℝ)+2*((b t).localBound/t/δ))
      atTop (nhds 0) := by
    have h1 := (SqTgScale_real hα d).inv_tendsto_atTop.const_mul (3:ℝ)
    simpa [div_eq_mul_inv] using h1.add ((hl.div_const δ).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl' ?_ ?_
  · filter_upwards [hc,hg] with t ht ht'
    have hc' : 0 ≤ (b t).cutoff := (by positivity : 0 ≤ δ*t).trans ht
    dsimp only [SqTgRatio]
    positivity
  filter_upwards [hc,hg,eventually_ge_atTop (1:ℕ),
    (SqTgScale_tendsto hα d).eventually_ge_atTop 10000,
    (SqTgScale_real hα d).eventually_ge_atTop (1/δ)] with t hct hgt ht ha hδ'
  have ht' : 0 < t := ht
  have h4 := SqTgScale_cutoff hα' ht ha hδ ((div_le_iff₀' hδ).mp hδ') hct
  refine (SqTgRatio_bound (by omega) h4).trans ?_
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [div_div, mul_comm (t:ℝ)]
  exact div_le_div_of_nonneg_left hgt (by positivity) hct

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}

theorem SqTgScale_delete (h : SqTgScaleInput b t a d C)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v) :
    a * (R.card - S.card) ≤ b.budget := by
  have ha := h.scale
  have hs : R.card ≤ S.card + d*SqTgPer a d := q.thin.2
  exact (Nat.mul_le_mul_left a (show R.card - S.card ≤ d * SqTgPer a d by omega)).trans
    ((SqTgTotal_small (by omega) h.cap).trans h.budget)

theorem SqTgScale_radius (ha : 10000 ≤ SqTgScale α d t) (r : ℕ) :
    SqTgQ α t ≤ (SqTgRad (SqTgScale α d t) d r)^30 ∧
      (SqTgRad (SqTgScale α d t) d r)^13 ≤ SqTgQ α t := by
  obtain ⟨hl,hu,hu'⟩ := SqTgScale_bounds ha
  exact SqTgRad_range (by omega) hl
    ((Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact hu.trans hu')) r

lemma sqDelocRange {f : ℕ} {ξ : ℝ}
    (h : ∀ x : E, SqTgDeloc S f ξ (SqTgEval A u x)) :
    ∀ y ∈ SqTgSpace A u S, SqTgDeloc univ f ξ y := by
  intro y hy
  obtain ⟨x,hx⟩ := SqTgSpace_iff.mp hy
  have he : y = fun i : S => SqTgEval A u x i := by
    funext i
    exact (hx i).trans (SqTgEval_apply A u x i).symm
  rw [he]
  exact SqTgDeloc_attach (h x)

theorem SqTgScale_deloc (h : SqTgScaleInput b t a d C) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v) (hc : 0 < b.cutoff) :
    ∀ y ∈ SqTgSpace (SqTgAdj A v) (SqTgRows u n) S,
      SqTgDeloc univ (SqTgRad a d r) (2*SqTgRatio b a) y := by
  exact sqDelocRange (A := SqTgAdj A v) (u := SqTgRows u n) (S := S)
    (SqTgChosen_deloc (SqTgSchedule_valid h) hi q
      (SqTgRatio_nonneg h) (SqTgRatio_small h r) (SqTgRatio_high h hc q.few.le))

theorem SqTgScale_parts (h : SqTgScaleInput b t a d C) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v) (hc : 0 < b.cutoff) :
    let B := SqTgEval (SqTgAdj A v) (SqTgRows u n)
    ∃ s : SqTgSpec B S, SqTgSeparated (1/(t:ℝ)^SqTgGapExp d C) s ∧
      ∀ (x : SqTgDual E r) (F : Finset ι), F ⊆ S → F.card ≤ SqTgRad a d r →
        SqTgEnergy F (B (SqTgPart s (SqTgLow s b.cutoff) x)) +
        SqTgEnergy F (B (SqTgPart s (SqTgLow s b.cutoff)ᶜ x)) ≤
          SqTgRatio b a * SqTgEnergy S (B x) := by
  obtain ⟨_,s,hsep,hscore⟩ := q.usable
  have hv := SqTgSchedule_valid h
  exact ⟨s,hsep,fun x _ hF hf => SqTgLeverage_parts hv.gap (hv.score r q.few).le s
    hsep hscore (SqTgChosen_local hv hi q) (SqTgRatio_nonneg h) (SqTgRatio_small h r)
    (SqTgRatio_high h hc q.few.le) x hF hf⟩

end



section
open Finset
section
variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {f : ℕ} {B : ℝ} {a : ι → ℤ}

noncomputable def SqTgLiftSpace (V : Submodule ℝ (ι → ℝ)) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  V.comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

noncomputable def SqTgDistance (V : Submodule ℝ (ι → ℝ)) (a : ι → ℤ) : ℝ :=
  Metric.infDist (WithLp.toLp 2 (fun i => (a i:ℝ))) (SqTgLiftSpace V : Set _)

lemma SqTgDistance_sq (a : ι → ℤ) (y : EuclideanSpace ℝ ι) :
    dist (WithLp.toLp 2 (fun i => (a i:ℝ))) y ^ 2 =
      SqTgEnergy univ (fun i => y i - (a i:ℝ)) := by
  rw [dist_comm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  rfl

theorem SqTgDistance_iff :
    SqTgDistance V a ^ 2 ≤ B ↔
      ∃ y ∈ V, SqTgEnergy univ (fun i => y i - (a i:ℝ)) ≤ B := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := (SqTgLiftSpace V).closed_of_finiteDimensional.exists_infDist_eq_dist
      ⟨0,(SqTgLiftSpace V).zero_mem⟩ (WithLp.toLp 2 (fun i => (a i:ℝ)))
    unfold SqTgDistance at h
    rw [he, SqTgDistance_sq] at h
    exact ⟨y.ofLp,hy,h⟩
  · rintro ⟨y,hy,hh⟩
    have hy' : WithLp.toLp 2 y ∈ (SqTgLiftSpace V : Set _) := hy
    refine (pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hy') 2).trans ?_
    rw [SqTgDistance_sq]
    exact hh

theorem SqTgSparse_distance (h : SqTgSparse V f B) (ha : SqTgDistance V a ^ 2 ≤ B) :
    ∃ e : ι → ℤ, SqCvSame V a e ∧ (univ.filter fun i => e i ≠ 0).card ≤ f := by
  obtain ⟨y,hy,he⟩ := SqTgDistance_iff.mp ha
  exact h a y hy he
end

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}
  {b : SqTgParams} {p : SqTgPlan}

theorem SqTgChosen_distance (q : SqTgChosen b p A u R S n v) (a : S → ℤ)
    (ha : SqTgDistance (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) a ^ 2 ≤ b.tolerance) :
    ∃ e : S → ℤ, SqCvSame (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) a e ∧
      (univ.filter fun i => e i ≠ 0).card ≤ p.radius r :=
  SqTgSparse_distance (SqTgClosed_attach v q.closed) ha

theorem SqTgChosen_lengths (q : SqTgChosen b p A u R S n v) (j : Fin r) :
    SqTgDistance (SqTgSpace A u S) (fun i : S => n j i) ^ 2 ≤ p.residual r := by
  refine SqTgDistance_iff.mpr ⟨SqTgOn A u S (v j),⟨v j,rfl⟩,?_⟩
  have hh := q.residual j
  rw [← SqTgEnergy_attach] at hh
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun i _ => sub_sq_comm _ _

theorem SqTgChosen_inverse (q : SqTgChosen b p A u R S n v)
    {y : S → ℝ} (hy : y ∈ SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) :
    ∃ x : SqTgDual E r, SqTgOn (SqTgAdj A v) (SqTgRows u n) S x = y ∧
      p.gap * ‖x‖^2 ≤ SqTgEnergy univ y := by
  obtain ⟨_,s,hs,_⟩ := q.usable
  obtain ⟨x,rfl⟩ := hy
  obtain ⟨x',hg,he⟩ := SqTgSeparated_preimage s hs x
  refine ⟨x',funext fun i => he i i.property,?_⟩
  rw [SqTgOn_energy]
  exact hg

end




section
open Filter Finset
variable {α K : ℝ} {a d t C z r : ℕ} {b : SqTgParams}

lemma SqTgScale_per (ha : 10000 ≤ SqTgScale α d t) (hd : d ≤ SqTgScale α d t) :
    SqTgScale α d t * (d*SqTgPer (SqTgScale α d t) d) ≤
      ⌊(SqTgQ α t:ℝ)^(1/10:ℝ)⌋₊ := by
  obtain ⟨hl,hu,hu'⟩ := SqTgScale_bounds ha
  have hp : 0 < SqTgScale α d t := by omega
  have hq : SqTgQ α t ≤ (SqTgScale α d t)^(11000*(d+1)) :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact hu.trans hu')
  exact (SqTgTotal_small hp hd).trans (SqTgScale_roots hp hl hq).1

lemma SqTgScale_range (ha : 10000 ≤ SqTgScale α d t) (r : ℕ) :
    (SqTgQ α t:ℝ)^(1/30:ℝ) ≤ (SqTgRad (SqTgScale α d t) d r:ℝ) ∧
      (SqTgRad (SqTgScale α d t) d r:ℝ) ≤ (SqTgQ α t:ℝ)^(1/13:ℝ) := by
  obtain ⟨hl,hu⟩ := SqTgScale_radius ha r
  have h1 := SqTgRoot_upper (k:=30) (j:=1) (a:=SqTgRad (SqTgScale α d t) d r)
    (q:=SqTgQ α t) (by decide) (by simpa)
  have h2 := SqTgRoot_lower (k:=13) (j:=1) (a:=SqTgRad (SqTgScale α d t) d r)
    (q:=SqTgQ α t) (by decide) (by simpa)
  norm_num only [one_div,Nat.cast_ofNat,pow_one] at h1 h2 ⊢
  exact ⟨h1,h2⟩

lemma SqTgDelete_bound {N : ℕ} (ha : 10000 ≤ SqTgScale α d t)
    (hd : d ≤ SqTgScale α d t) (hn : N ≤ d*SqTgPer (SqTgScale α d t) d) :
    (N:ℝ)/(SqTgQ α t:ℝ)^(1/10:ℝ) ≤ 1/(SqTgScale α d t:ℝ) := by
  have hp : 0 < SqTgScale α d t := by omega
  have hq : 0 < SqTgQ α t := lt_of_lt_of_le (pow_pos hp _) (SqTgScale_bounds ha).1
  have he := (Nat.mul_le_mul_left (SqTgScale α d t) hn).trans (SqTgScale_per ha hd)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact ((Nat.cast_le (α := ℝ)).mpr he).trans' (le_of_eq (Nat.cast_mul _ _).symm)
    |>.trans (Nat.floor_le (by positivity))

theorem SqTgDelete_tendsto (hα : 0 < α) (d : ℕ) {N : ℕ → ℕ}
    (hn : ∀ᶠ t : ℕ in atTop, N t ≤ d*SqTgPer (SqTgScale α d t) d) :
    Tendsto (fun t => (N t:ℝ)/(SqTgQ α t:ℝ)^(1/10:ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun t => 1/(SqTgScale α d t:ℝ)) atTop (nhds 0) := by
    simp only [one_div]
    exact (SqTgScale_real hα d).inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [hn,(SqTgScale_tendsto hα d).eventually_ge_atTop 10000,
    (SqTgScale_tendsto hα d).eventually_ge_atTop d] with t ht ha hd
  exact SqTgDelete_bound ha hd ht

variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
    {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}

theorem SqTgChosen_residual_power (h : SqTgCampaign b α K C z t)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v) :
    SqTgResidual A u S n v (SqTgGrowth d ^ d*K*(Real.log t)^z) := by
  have hh : SqTgGrowth d ^ r * b.tolerance ≤ SqTgGrowth d ^ d*K*(Real.log t)^z := by
    rw [mul_assoc (SqTgGrowth d ^ d)]
    exact mul_le_mul (pow_le_pow_right₀ (SqTgGrowth_ge d) q.few.le) h.tolerance
      h.cells (pow_nonneg (zero_le_one.trans (SqTgGrowth_ge d)) _)
  exact SqTgResidual_mono q.residual Subset.rfl hh

theorem SqTgChosen_length_log (h : SqTgCampaign b α K C 10 t)
    (ht : 1 ≤ t)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v) (j : Fin r) :
    SqTgDistance (SqTgSpace A u S) (fun i : S => n j i) ≤
      Real.sqrt (SqTgGrowth d ^ d*K)*(Real.log t)^5 := by
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast ht)
  have hh := SqTgChosen_lengths q j
  have h1 : SqTgGrowth d ^ r*b.tolerance ≤ SqTgGrowth d ^ d*(K*(Real.log t)^10) :=
    mul_le_mul (pow_le_pow_right₀ (SqTgGrowth_ge d) q.few.le) h.tolerance h.cells
      (pow_nonneg (zero_le_one.trans (SqTgGrowth_ge d)) _)
  rw [← sq_le_sq₀ (show 0 ≤ SqTgDistance _ _ from Metric.infDist_nonneg) (by positivity),
    mul_pow,← pow_mul]
  refine (hh.trans h1).trans ?_
  rw [← mul_assoc,show 5*2 = 10 by decide]
  rw [Real.sq_sqrt']
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)



theorem SqTgSelect_eventually [FiniteDimensional ℝ E]
    (hα : 0 < α) (hα' : α ≤ 1) (K : ℝ) (C z : ℕ) :
    ∃ d : ℕ, ∀ᶠ t : ℕ in atTop,
      ∀ (b : SqTgParams) (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (R : Finset ι),
      SqTgCampaign b α K C z t → SqTgInputs b A u R →
      let a := SqTgScale α d t
      let p := SqTgSchedule b t a d C
      SqTgScaleInput b t a d C ∧
      ∃ (r : ℕ) (S : Finset ι) (n : Fin r → ι → ℤ) (v : Fin r → E),
        SqTgChosen b p A u R S n v ∧
        a*(R.card-S.card) ≤ ⌊(SqTgQ α t:ℝ)^(1/10:ℝ)⌋₊ ∧
        ((SqTgQ α t:ℝ)^(1/30:ℝ) ≤ (p.radius r:ℝ) ∧
          (p.radius r:ℝ) ≤ (SqTgQ α t:ℝ)^(1/13:ℝ)) ∧
        SqTgResidual A u S n v (SqTgGrowth d ^ d*K*(Real.log t)^z) ∧
        SqTgTiny (SqTgAdj A v) (SqTgRows u n) S (t^SqTgColorExp d C)
          (1/(t:ℝ)^300) (1/(t:ℝ)^10) := by
  obtain ⟨d,hd⟩ := SqTgCap_exists hα C
  refine ⟨d,?_⟩
  filter_upwards [SqTgScale_eventually hα hα' K z hd] with t ht
  intro b A u R hb hi
  have hs := ht b hb
  have hv := SqTgSchedule_valid hs
  obtain ⟨r,S,n,v,q⟩ := SqTgSelect hv hi
  refine ⟨hs,r,S,n,v,q,?_,SqTgScale_range hs.scale r,
    SqTgChosen_residual_power hb q,SqTgChosen_tiny hv hi q⟩
  have hthin : R.card ≤ S.card + d*SqTgPer (SqTgScale α d t) d := q.thin.2
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_iff_le_add'.mpr hthin)).trans
    (SqTgScale_per hs.scale hs.cap)

end


section

open Finset

variable {G : Type*} [AddCommGroup G] {K Ω : Type*}


lemma SqTrFourier_near (U : Finset G) (χ : G →+ UnitAddCircle)
    (h : ∀ x ∈ U, ‖χ x‖ ≤ 1 / 16) : (U.card : ℝ) / 2 ≤ ‖SqTrFourier U id χ‖ := by
  have he (x : G) (hx : x ∈ U) : 1 / 2 ≤ (SqTrExp (χ x)).re := by
    have hc := (SqTr_chord_upper (χ x)).trans (mul_le_mul_of_nonneg_left (h x hx) (by norm_num))
    have hr := Complex.re_le_norm (1 - SqTrExp (χ x))
    rw [norm_sub_rev, Complex.sub_re, Complex.one_re] at hr
    linarith only [hc, hr]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [SqTrFourier, Complex.re_sum]
  simpa [div_eq_mul_inv] using (sum_le_sum he)


lemma SqTrFourier_shift (A : Finset Ω) (χ : Ω → G →+ UnitAddCircle) (U : Finset G)
    (horth : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0)
    (ψ : G →+ UnitAddCircle) :
    ∑ a ∈ A, ‖SqTrFourier U id (χ a - ψ)‖ ^ 2 = (A.card : ℝ) * U.card := by
  apply SqTrFourier_parseval A (fun a => χ a - ψ) U
  intro x hx y hy hne
  have hs (r s : UnitAddCircle) : SqTrExp (r - s) = SqTrExp r * SqTrExp (-s) := by
    rw [sub_eq_add_neg, SqTrExp_add]
  simp only [AddMonoidHom.sub_apply, hs, ← sum_mul, horth x hx y hy hne, zero_mul]



theorem SqTr_projection_centers (U : Finset G) (C : Finset K)
    (ψ : K → G →+ UnitAddCircle)
    (hcov : ∀ χ : G →+ UnitAddCircle, ∃ k ∈ C, ∀ x ∈ U, ‖χ x - ψ k x‖ ≤ 1 / 16) :
    U.card ≤ 4 * C.card := by
  classical
  by_cases hu : U.Nonempty
  · obtain ⟨Ω, A, ha, χ, ho⟩ :=
      SqTr_orthogonal_sample ((U ×ˢ U).image fun p => p.1 - p.2)
    have horth : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∑ a ∈ A, SqTrExp (χ a (x - y)) = 0 :=
      fun x hx y hy hne => ho _ (mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩)
        (sub_ne_zero.mpr hne)
    have hl (a : Ω) (_ha : a ∈ A) :
        ((U.card : ℝ) / 2)^2 ≤ ∑ k ∈ C, ‖SqTrFourier U id (χ a - ψ k)‖ ^ 2 := by
      obtain ⟨k, hk, h⟩ := hcov (χ a)
      refine le_trans ?_ (single_le_sum (f := fun k => ‖SqTrFourier U id (χ a - ψ k)‖ ^ 2)
        (fun _ _ => sq_nonneg _) hk)
      exact pow_le_pow_left₀ (by positivity) (SqTrFourier_near U (χ a - ψ k) h) _
    have hs := sum_le_sum hl
    rw [sum_comm (s := A) (t := C), sum_const, nsmul_eq_mul] at hs
    simp_rw [SqTrFourier_shift A χ U horth, sum_const, nsmul_eq_mul] at hs
    have hp : (0 : ℝ) < A.card * (U.card : ℝ) :=
      mul_pos (by exact_mod_cast ha.card_pos) (by exact_mod_cast hu.card_pos)
    suffices (U.card : ℝ) ≤ 4 * (C.card : ℝ) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ hp
    linarith only [hs]
  · simp [not_nonempty_iff_eq_empty.mp hu]


theorem SqTr_projection_partition [Fintype K] (U : Finset G)
    (col : (G →+ UnitAddCircle) → K)
    (hpart : ∀ χ ψ, col χ = col ψ → ∀ x ∈ U, ‖χ x - ψ x‖ ≤ 1 / 16) :
    U.card ≤ 4 * Fintype.card K := by
  classical
  have hex (k : K) : ∃ ψ, ∀ χ, col χ = k → col χ = col ψ := by
    by_cases h : ∃ χ, col χ = k
    · obtain ⟨ψ, hp⟩ := h
      exact ⟨ψ, fun χ hc => hc.trans hp.symm⟩
    · exact ⟨0, fun χ hc => (h ⟨χ, hc⟩).elim⟩
  choose ψ hψ using hex
  exact SqTr_projection_centers U univ ψ fun χ =>
    ⟨col χ, mem_univ _, hpart χ _ (hψ _ χ rfl)⟩


theorem SqTr_projection_set [Fintype K] (S : Set G)
    (col : (G →+ UnitAddCircle) → K)
    (hpart : ∀ χ ψ, col χ = col ψ → ∀ x ∈ S, ‖χ x - ψ x‖ ≤ 1 / 16) :
    ∃ U : Finset G, (U : Set G) = S ∧ U.card ≤ 4 * Fintype.card K := by
  classical
  have hb (U : Finset G) (hU : (U : Set G) ⊆ S) : U.card ≤ 4 * Fintype.card K :=
    SqTr_projection_partition U col (fun χ ψ hc x hx => hpart _ _ hc x (hU hx))
  have hs : S.Finite := by
    by_contra h
    obtain ⟨U, hU, hn⟩ := Set.Infinite.exists_subset_card_eq h (4 * Fintype.card K + 1)
    have := hb U hU
    omega
  exact ⟨hs.toFinset, hs.coe_toFinset, hb _ hs.coe_toFinset.subset⟩



theorem SqTr_projection_quotient [Fintype K] (L : AddSubgroup G) (S : Set G)
    (col : (G →+ UnitAddCircle) → K)
    (hpart : ∀ χ ψ, L ≤ χ.ker → L ≤ ψ.ker → col χ = col ψ →
      ∀ x ∈ S, ‖χ x - ψ x‖ ≤ 1 / 16) :
    ∃ U : Finset (G ⧸ L), (U : Set (G ⧸ L)) = (QuotientAddGroup.mk' L) '' S ∧
      U.card ≤ 4 * Fintype.card K := by
  let π := QuotientAddGroup.mk' L
  have hann (χ : (G ⧸ L) →+ UnitAddCircle) : L ≤ (χ.comp π).ker := by
    intro x hx
    show χ (π x) = 0
    rw [show π x = 0 from (QuotientAddGroup.eq_zero_iff x).mpr hx, map_zero]
  apply SqTr_projection_set _ (fun χ => col (χ.comp π))
  rintro χ ψ hc _ ⟨x, hx, rfl⟩
  exact hpart _ _ (hann χ) (hann ψ) hc _ hx

end




section
open Finset
open scoped RealInnerProductSpace
variable {ι Γ E F : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] {r a t d C : ℕ} {u : ι → Γ}
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S R : Finset ι} {b : SqTgParams} {p : SqTgPlan}
    {n : Fin r → ι → ℤ} {v : Fin r → E} {H : ℝ}

lemma SqTgMinimal (B : E →ₗ[ℝ] F) {x y : E} (hx : x ∈ (LinearMap.ker B)ᗮ)
    (hy : B y = B x) : ‖x‖^2 ≤ ‖y‖^2 := by
  have hh : y-x ∈ LinearMap.ker B := by rw [LinearMap.mem_ker, map_sub, hy, sub_self]
  have h0 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (y-x) x
    ((Submodule.mem_orthogonal _ _).mp hx _ hh)
  rw [sub_add_cancel] at h0
  linarith only [h0,sq_nonneg ‖y-x‖]

lemma SqTgMinimal_exists [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] F) (x : E) :
    ∃ y ∈ (LinearMap.ker B)ᗮ, B y = B x := by
  let K := LinearMap.ker B
  have h0 : B (K.starProjection x) = 0 := K.starProjection_apply_mem x
  exact ⟨x-K.starProjection x,K.sub_starProjection_mem_orthogonal x,
    by rw [map_sub,h0,sub_zero]⟩

theorem SqTgChosen_minimal (q : SqTgChosen b p A u R S n v) (hg : 0 ≤ p.gap)
    (x : SqTgDual E r)
    (hx : x ∈ (LinearMap.ker (SqTgOn (SqTgAdj A v) (SqTgRows u n) S))ᗮ) :
    p.gap*‖x‖^2 ≤ SqTgEnergy S (SqTgEval (SqTgAdj A v) (SqTgRows u n) x) := by
  obtain ⟨y,hy,hh⟩ := SqTgChosen_inverse q
    (y := SqTgOn (SqTgAdj A v) (SqTgRows u n) S x) ⟨x,rfl⟩
  rw [SqTgOn_energy] at hh
  exact (mul_le_mul_of_nonneg_left (SqTgMinimal _ hx hy) hg).trans hh

lemma SqTgEnergy_l1 (S : Finset ι) (x : ι → ℝ) :
    SqTgEnergy S x ≤ (∑ i ∈ S, |x i|)^2 := by
  simpa only [SqTgEnergy,sq_abs] using
    sum_sq_le_sq_sum_of_nonneg (s := S) (f := fun i => |x i|) (fun i _ => abs_nonneg _)

lemma SqTgGap_inverse {x : ℝ} (ht : 0 < t) (hH : 0 ≤ H)
    (h : 1/(t:ℝ)^SqTgGapExp d C * x^2 ≤ H^2) :
    x ≤ (t:ℝ)^(150+SqTgColorExp d C)*H := by
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at h
  have hh : x^2 ≤ ((t:ℝ)^(150+SqTgColorExp d C)*H)^2 := by
    rw [mul_pow,← pow_mul,show (150+SqTgColorExp d C)*2 = SqTgGapExp d C by
      unfold SqTgGapExp; omega,mul_comm]
    exact h
  exact (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq (abs_of_nonneg (by positivity)))

theorem SqTgChosen_polar [FiniteDimensional ℝ E] (h : SqTgScaleInput b t a d C)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v)
    (x : SqTgDual E r) (hx : ∑ i ∈ S, |SqTgAdj A v x (SqTgRows u n i)| ≤ H) :
    ∃ y ∈ (LinearMap.ker (SqTgOn (SqTgAdj A v) (SqTgRows u n) S))ᗮ,
      (∀ i ∈ S, SqTgAdj A v y (SqTgRows u n i) = SqTgAdj A v x (SqTgRows u n i)) ∧
      ‖y‖ ≤ (t:ℝ)^(150+SqTgColorExp d C)*H := by
  obtain ⟨y,hy,he⟩ := SqTgMinimal_exists (SqTgOn (SqTgAdj A v) (SqTgRows u n) S) x
  have he' (i : ι) (hi : i ∈ S) :
      SqTgAdj A v y (SqTgRows u n i) = SqTgAdj A v x (SqTgRows u n i) :=
    congrFun he ⟨i,hi⟩
  have h0 := sum_nonneg (s := S) (f := fun i => |SqTgAdj A v x (SqTgRows u n i)|)
    (fun _ _ => abs_nonneg _)
  have ht := h.order
  have ha := h.scale
  refine ⟨y,hy,he',SqTgGap_inverse (d:=d) (C:=C) (by omega) (h0.trans hx) ?_⟩
  refine (SqTgChosen_minimal q (SqTgSchedule_valid h).gap.le y hy).trans ?_
  rw [SqTgEnergy_congr (x := SqTgEval (SqTgAdj A v) (SqTgRows u n) y)
    (y := SqTgEval (SqTgAdj A v) (SqTgRows u n) x) he']
  exact (SqTgEnergy_l1 _ _).trans (pow_le_pow_left₀ h0 hx 2)

lemma SqTgScale_short (ht : (100:ℝ) ≤ t) :
    (t:ℝ)^2 * (1/(t:ℝ)^10) ≤ 1/16 := by
  have h0 : (0:ℝ) < t := by linarith
  have h8 : (16:ℝ) ≤ (t:ℝ)^8 := by linarith [SqTgPower_le ht (n := 8) (by decide)]
  rw [show (t:ℝ)^10 = (t:ℝ)^2 * (t:ℝ)^8 by ring, ← div_div, mul_div_assoc',
    mul_div_cancel₀ _ (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num) h8

theorem SqTgChosen_projection (h : SqTgScaleInput b t a d C)
    (hi : SqTgInputs b A u R)
    (q : SqTgChosen b (SqTgSchedule b t a d C) A u R S n v)
    (D : Set (SqTgGroup Γ r))
    (hD : ∀ x : SqTgDual E r, ∀ g ∈ D, |SqTgAdj A v x g| ≤ (t:ℝ)^2*‖x‖) :
    let L := SqTgSpan (SqTgRows u n) S
    ∃ U : Finset (SqTgGroup Γ r ⧸ L), (U : Set _) = (QuotientAddGroup.mk' L) '' D ∧
      U.card ≤ 4*t^SqTgColorExp d C := by
  have ht := h.order
  have ha := h.scale
  have h100 : (100:ℝ) ≤ t := by exact_mod_cast (show 100 ≤ t by omega)
  have hT := SqTgChosen_tiny (SqTgSchedule_valid h) hi q
  obtain ⟨col,hc⟩ := SqTgTiny_packet hT (by dsimp only [SqTgSchedule]; positivity) D
    (fun x hx g hg => (hD x g hg).trans ((mul_le_mul_of_nonneg_left hx
      (sq_nonneg _)).trans (SqTgScale_short h100)))
  obtain ⟨U,hU,hcard⟩ := SqTr_projection_quotient (SqTgSpan (SqTgRows u n) S) D col hc
  refine ⟨U,hU,hcard.trans ?_⟩
  rw [Fintype.card_fin]
  exact le_rfl

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}
  {c L Λ a D : ℝ} {b : SqTgParams} {p : SqTgPlan}

noncomputable def SqTgBasePart {I : Type*} (r : ℕ) (main : E → I → ℝ)
    (w : SqTgDual E r) : I → ℝ := main w.fst

omit [InnerProductSpace ℝ E] in
theorem SqTgCross_tags {I : Type*} [Fintype I] (r : ℕ) {main off : E → I → ℝ}
    (hc : 0 ≤ c) (hΛ : 0 ≤ Λ)
    (h : SqTgCross main off (fun x => ‖x‖^2) c Λ L a) :
    SqTgCross (SqTgBasePart r main) (SqTgBasePart r off) (fun w => ‖w‖^2) c Λ L a := by
  intro w e he heL hw hh
  exact h w.fst e he heL ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (WithLp.norm_fst_le _ w) _) hc) hΛ).trans hw) hh



def SqTgOffset (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (main off : E → S → ℝ) (c L : ℝ) : Prop :=
  ∀ x : E, c * ‖x‖^2 ≤ 5*L →
    (∀ i : S, |A x (u i) - main x i| ≤ 1/24) ∧
    SqTgEnergy univ (fun i : S => main x i + off x i - A x (u i)) ≤ c * ‖x‖^2/50

variable {main off : E → S → ℝ}

lemma SqTgExtra_sup (h : SqTgResidual A u S n v D)
    (hc : 0 < c) (hd : 0 ≤ D) (hs : (r:ℝ)*D * (5*L) ≤ c*(1/24:ℝ)^2)
    (w : SqTgDual E r) (hw : c * ‖w‖^2 ≤ 5*L) (i : S) :
    |SqTgExtra A u n v w i| ≤ 1/24 := by
  apply SqTgEnergy_bound i.property (by norm_num)
  refine (SqTgExtra_bound h hd w).trans ?_
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (r:ℝ)*D)).trans hs

theorem SqTgOffset_tags (h : SqTgResidual A u S n v D)
    (hc : 0 < c) (hd : 0 ≤ D) (hs : (r:ℝ)*D * (5*L) ≤ c*(1/24:ℝ)^2)
    (he : (r:ℝ)*D ≤ c/50) (hb : SqTgOffset A u S main off c L)
    (w : SqTgDual E r) (hw : c * ‖w‖^2 ≤ 5*L) :
    let hi := SqTgOn (SqTgAdj A v) (SqTgRows u n) S w
    (∀ i : S, |hi i - main w.fst i| ≤ 1/12) ∧
    SqTgEnergy univ (fun i : S => main w.fst i + off w.fst i - hi i) ≤ c * ‖w‖^2/25 := by
  have hw' := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (WithLp.norm_fst_le _ w) _) hc.le).trans hw
  obtain ⟨hb1, hb2⟩ := hb w.fst hw'
  constructor
  · intro i
    change |A w.fst (u i) + SqTgExtra A u n v w i - main w.fst i| ≤ 1/12
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith [hb1 i, SqTgExtra_sup h hc hd hs w hw i])
  · let d (i : S) := SqTgExtra A u n v w i
    let y (i : S) := main w.fst i + off w.fst i - A w.fst (u i)
    have he' : SqTgEnergy univ d ≤ c/50 * ‖w.snd‖^2 := by
      unfold d
      rw [SqTgEnergy_attach]
      exact (SqTgExtra_energy h w).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    have hb' : SqTgEnergy univ y ≤ c*‖w.fst‖^2/50 := hb2
    have hh := SqTgEnergy_sub univ y d
    change SqTgEnergy univ (fun i : S => main w.fst i + off w.fst i -
        (A w.fst (u i) + d i)) ≤ c * ‖w‖^2/25
    simp_rw [← sub_sub]
    refine hh.trans ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith only [hb', he']


theorem SqTgChosen_low (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b p A u R S n v)
    (hsmall : (p.radius r:ℝ)*p.score r ≤ 1/200)
    (hhigh : SqTgLocalBound b p r ≤ (1/200)*b.cutoff)
    (htol : b.tolerance = 4*L) (hc : 0 < b.cutoff) (hΛ : 0 < Λ)
    {w : ℝ} (hu : 0 < w)
    (hcut : 5*L ≤ (p.radius r:ℝ)*(w/Λ)^2) (hpoint : p.score r*(5*L) ≤ (1/12:ℝ)^2)
    (hs : (r:ℝ)*p.residual r * (5*L) ≤ b.cutoff*(1/24:ℝ)^2)
    (hb : SqTgOffset A u S main off b.cutoff L)
    (hP : SqTgCross main off (fun x => ‖x‖^2) b.cutoff Λ L a)
    {m : S → ℤ} {x : S → ℝ} {E₀ : ℝ}
    (hx : x ∈ SqCvCell (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) m)
    (he : ∑ i, SqCvH Λ w (x i) = E₀) (hL : E₀ ≤ L) :
    ∃ e : S → ℤ, SqCvSame (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) m e ∧
      ((univ.filter fun i => e i ≠ 0).card : ℝ) ≤ a*E₀ ∧
      (∑ i, (e i : ℝ)^2) ≤ 20*L := by
  obtain ⟨hr,hd,hsp⟩ := SqTgChosen_round h hi q hsmall hhigh
  rw [htol] at hr
  have he' : (r:ℝ)*p.residual r ≤ b.cutoff/50 := by
    unfold SqTgLocalBound at hhigh
    linarith [h.base]
  exact SqTgRound_low hΛ hu (h.score r q.few).le hcut hpoint hr hd hsp
    (SqTgOffset_tags q.residual hc (h.residual r q.few.le) hs he' hb)
    (SqTgCross_tags r hc.le hΛ.le hP) hx he hL

end




section
open Finset

variable {ι : Type*} [Fintype ι] {Λ u : ℝ}

theorem SqCvCell_compact (V : Submodule ℝ (ι → ℝ)) (n : ι → ℤ) :
    IsCompact (SqCvCell V n) := by
  let T : (ι → ℝ) → (ι → ℝ) := fun x i => x i + n i
  have he : SqCvCell V n = T ⁻¹' (V : Set (ι → ℝ)) ∩
      Set.Icc (fun _ => -(1/2 : ℝ)) (fun _ => 1/2) := by
    ext x
    simp only [SqCvCell, Set.mem_ofPred_eq, abs_le, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Icc, Pi.le_def, forall_and, T]
    rfl
  rw [he]
  exact isCompact_Icc.inter_left (V.closed_of_finiteDimensional.preimage (by unfold T; fun_prop))

omit [Fintype ι] in
theorem SqCvCell_interpolate {V : Submodule ℝ (ι → ℝ)} {n : ι → ℤ} {x y : ι → ℝ}
    (hx : x ∈ SqCvCell V n) (hy : y ∈ SqCvCell V n) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (fun i => (1-t) * x i + t * y i) ∈ SqCvCell V n := by
  constructor
  · convert V.add_mem (V.smul_mem (1-t) hx.1) (V.smul_mem t hy.1) using 1
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · intro i
    have h := abs_add_le ((1-t)*x i) (t*y i)
    simp only [abs_mul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht')] at h
    linarith [mul_le_mul_of_nonneg_left (hx.2 i) (sub_nonneg.mpr ht'),
      mul_le_mul_of_nonneg_left (hy.2 i) ht]


theorem SqCvB_upper (hΛ : 0 < Λ) (hu : 0 ≤ u) (x z : ℝ) :
    SqCvB Λ u z ≤ SqCvB Λ u x + SqCvClip Λ u x * (z-x) + Λ/2 * (z-x)^2 := by
  have hn := SqCvClip_normal Λ x (SqCvClip_bound Λ hu z)
  have he := sq_nonneg (SqCvClip Λ u z - SqCvClip Λ u x - Λ*(z-x))
  unfold SqCvB
  field_simp
  nlinarith

theorem SqCvH_upper (hΛ : 0 < Λ) (hu : 0 ≤ u) (x y : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    SqCvH Λ u ((1-t)*x+t*y) ≤ SqCvH Λ u x +
      t * ((y^2/4 + (SqCvClip Λ u x * y - (SqCvClip Λ u x)^2/(2*Λ))) - SqCvH Λ u x) +
      t^2 * (Λ/2 * (y-x)^2) := by
  have hb := SqCvB_upper hΛ hu x ((1-t)*x+t*y)
  have hc := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (y-x))
  unfold SqCvH
  unfold SqCvB at hb ⊢
  linear_combination hb + hc / 4

theorem SqCv_first_order {c d : ℝ} (hd : 0 ≤ d)
    (ht : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t*c + t^2*d) : 0 ≤ c := by
  by_contra! h
  have hd' : 0 < d+1 := by linarith
  let t := min 1 (-c/(d+1))
  have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr h) hd')
  have hs : t*(d+1) ≤ -c := (le_div_iff₀ hd').mp (min_le_right _ _)
  have hk : t*c + t^2*d < 0 := by
    have := mul_neg_of_pos_of_neg ht0 (show c + t*d < 0 by linarith)
    nlinarith
  exact hk.not_ge (ht t ht0 (min_le_left _ _))


theorem SqCv_support (hΛ : 0 < Λ) (hu : 0 ≤ u)
    {V : Submodule ℝ (ι → ℝ)} {n : ι → ℤ} {E : ℝ}
    (hE : ∀ x ∈ SqCvCell V n, E ≤ ∑ i, SqCvH Λ u (x i)) :
    ∃ b : ι → ℝ, (∀ i, |b i| ≤ u) ∧ ∀ y ∈ SqCvCell V n,
      E ≤ ∑ i, ((y i)^2/4 + (b i * y i - (b i)^2/(2*Λ))) := by
  by_cases hn : (SqCvCell V n).Nonempty
  · have hc : Continuous (fun x : ι → ℝ => ∑ i, SqCvH Λ u (x i)) :=
      continuous_finsetSum _ (fun i _ => (SqCvH_continuous Λ u).comp (continuous_apply i))
    obtain ⟨x, hx, hmin⟩ := (SqCvCell_compact V n).exists_isMinOn hn hc.continuousOn
    let b := fun i => SqCvClip Λ u (x i)
    refine ⟨b, fun i => SqCvClip_bound Λ hu (x i), fun y hy => ?_⟩
    apply (hE x hx).trans
    apply sub_nonneg.mp
    refine SqCv_first_order (d := ∑ i, Λ/2 * (y i-x i)^2)
      (sum_nonneg fun i _ => by positivity) (fun t ht ht' => ?_)
    have hm := isMinOn_iff.mp hmin _ (SqCvCell_interpolate hx hy ht.le ht')
    have hupp := sum_le_sum (s := univ) (fun i _ => SqCvH_upper hΛ hu (x i) (y i) ht.le ht')
    dsimp [b]
    simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at hupp ⊢
    linarith only [hm, hupp]
  · exact ⟨0, fun i => by simpa using hu, fun y hy => (hn ⟨y, hy⟩).elim⟩

end




section
open Finset

variable {ι κ : Type*} [Fintype ι]


def SqCvParity (v : ι → κ → ℤ) (h : ℕ) : Prop :=
  ∀ q : ι → ℤ, (∀ j, ∑ i, q i * v i j = 0) →
    ∃ e : ι → ℤ, (∀ j, ∑ i, e i * v i j = 0) ∧
      (∀ i, |e i| ≤ (h : ℤ)) ∧ ∀ i, (2 : ℤ) ∣ q i - e i


def SqCvRound (v : ι → κ → ℤ) (h : ℕ) : Prop :=
  ∀ z : κ → ℤ, (∃ b : ι → ℤ, ∀ j, ∑ i, b i * v i j = z j) →
    (∃ x : ι → ℝ, (∀ j, ∑ i, x i * (v i j : ℝ) = (z j : ℝ)) ∧
      ∀ i, |x i| ≤ (h : ℝ)) →
    ∃ e : ι → ℤ, (∀ j, ∑ i, e i * v i j = z j) ∧ ∀ i, |e i| ≤ 2 * (h : ℤ)

variable {v : ι → κ → ℤ} {h : ℕ}

theorem SqCvParity.dyadic (hp : SqCvParity v h) (n : ℕ)
    (q : ι → ℤ) (hq : ∀ j, ∑ i, q i * v i j = 0) :
    ∃ b : ι → ℤ, (∀ j, ∑ i, b i * v i j = 0) ∧
      ∀ i, |(2 : ℤ)^n * b i - q i| ≤ (2^n - 1) * (h : ℤ) := by
  induction n generalizing q with
  | zero => exact ⟨q, hq, by simp⟩
  | succ n ih =>
    obtain ⟨e, he, heh, hd⟩ := hp q hq
    choose p hpe using hd
    have hh : ∀ j, ∑ i, p i * v i j = 0 := by
      intro j
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      simp only [mul_sum, ← mul_assoc, ← hpe, sub_mul, sum_sub_distrib, hq, he, sub_zero, mul_zero]
    obtain ⟨b, hb, hi⟩ := ih p hh
    refine ⟨b, hb, fun i => ?_⟩
    calc
      _ = |2 * (2^n * b i - p i) - e i| := by
        congr 1
        rw [pow_succ]
        linear_combination -(hpe i)
      _ ≤ |2 * (2^n * b i - p i)| + |e i| := abs_sub _ _
      _ ≤ 2 * ((2^n - 1) * (h : ℤ)) + h := by
        rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hi i) (by decide)) (heh i)
      _ = _ := by rw [pow_succ]; ring


theorem SqCv_floor_box (v : ι → κ → ℤ) (x : ι → ℝ)
    (hx : ∀ j, ∑ i, x i * (v i j : ℝ) = 0) (t : ℝ) (j : κ) :
    |∑ i, ⌊t * x i⌋ * v i j| ≤ ∑ i, |v i j| := by
  have eq : (∑ i, (⌊t * x i⌋ : ℝ) * (v i j : ℝ)) =
      ∑ i, ((⌊t * x i⌋ : ℝ) - t * x i) * (v i j : ℝ) := by
    simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, hx, mul_zero, sub_zero]
  have hreal : |∑ i, (⌊t * x i⌋ : ℝ) * (v i j : ℝ)| ≤ ∑ i, |(v i j : ℝ)| := by
    rw [eq]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
    rw [abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact abs_le.mpr (by constructor <;> linarith [Int.floor_le (t * x i), Int.lt_floor_add_one (t * x i)])
  exact_mod_cast hreal

variable [Fintype κ]



theorem SqCv_dyadic_approx (v : ι → κ → ℤ) (x : ι → ℝ)
    (hx : ∀ j, ∑ i, x i * (v i j : ℝ) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (q : ι → ℤ), (∀ j, ∑ i, q i * v i j = 0) ∧
      ∀ i, |(q i : ℝ) - 2^n * x i| < 2^n * ε := by
  classical
  let B (j : κ) := ∑ i, |v i j|
  let r (n : ℕ) (i : ι) := ⌊(2 : ℝ)^n * x i⌋
  let code : ℕ → ∀ j : κ, Set.Icc (-(B j)) (B j) :=
    fun n j => ⟨∑ i, r n i * v i j, abs_le.mp (SqCv_floor_box v x hx (2^n) j)⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber code
  have hS : (code ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  obtain ⟨k, hk⟩ := hS.nonempty
  let M := 1 + ∑ i, |(r k i : ℝ)|
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / ε) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn, hnN⟩ := hS.exists_gt N
  have hM : M < 2^n * ε :=
    (div_lt_iff₀ hε).mp (hN.trans_le (pow_le_pow_right₀ (by norm_num) hnN.le))
  refine ⟨n, fun i => r n i - r k i, ?_, ?_⟩
  · intro j
    simp only [sub_mul, sum_sub_distrib]
    apply sub_eq_zero.mpr
    have heq : code n = code k := (show code n = c from hn).trans (show code k = c from hk).symm
    exact congrArg Subtype.val (congrFun heq j)
  · intro i
    rw [Int.cast_sub, sub_right_comm]
    refine (abs_sub _ _).trans_lt (lt_of_le_of_lt ?_ hM)
    apply add_le_add _ (single_le_sum (f := fun i => |(r k i : ℝ)|)
      (fun i _ => abs_nonneg _) (mem_univ i))
    dsimp [r]
    exact abs_le.mpr (by constructor <;> linarith [Int.floor_le (2^n * x i),
      Int.lt_floor_add_one (2^n * x i)])


theorem SqCvParity.realApprox (hp : SqCvParity v h) (x : ι → ℝ)
    (hx : ∀ j, ∑ i, x i * (v i j : ℝ) = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ι → ℤ, (∀ j, ∑ i, b i * v i j = 0) ∧ ∀ i, |(b i : ℝ) - x i| < h + ε := by
  obtain ⟨n, q, hq, hclose⟩ := SqCv_dyadic_approx v x hx ε hε
  obtain ⟨b, hb, hd⟩ := hp.dyadic n q hq
  refine ⟨b, hb, fun i => ?_⟩
  have hd' : |(2 : ℝ)^n * b i - q i| ≤ (2^n - 1) * (h : ℝ) := by exact_mod_cast hd i
  have hp2 : (0 : ℝ) < 2^n := by positivity
  apply lt_of_mul_lt_mul_left _ hp2.le
  rw [← abs_of_pos hp2, ← abs_mul, mul_sub, abs_of_pos hp2]
  exact (abs_sub_le _ (q i : ℝ) _).trans_lt (by linarith [hclose i, Nat.cast_nonneg (α := ℝ) h])



theorem SqCvParity.roundReal (hp : SqCvParity v h) (z : κ → ℤ) (R : ℝ)
    (b : ι → ℤ) (hb : ∀ j, ∑ i, b i * v i j = z j)
    (x : ι → ℝ) (hx : ∀ j, ∑ i, x i * (v i j : ℝ) = (z j : ℝ))
    (hR : ∀ i, |x i| ≤ R) :
    ∃ e : ι → ℤ, (∀ j, ∑ i, e i * v i j = z j) ∧ ∀ i, |e i| ≤ ⌊R⌋ + (h : ℤ) := by
  have hker : ∀ j, ∑ i, (x i - b i) * (v i j : ℝ) = 0 := by
    intro j
    simp only [sub_mul, sum_sub_distrib, hx]
    exact sub_eq_zero.mpr (by exact_mod_cast (hb j).symm)
  obtain ⟨p, hp0, he⟩ := hp.realApprox (fun i => x i - b i) hker
    (⌊R⌋ + 1 - R) (sub_pos.mpr (Int.lt_floor_add_one R))
  refine ⟨fun i => p i + b i, ?_, fun i => ?_⟩
  · intro j
    simp only [add_mul, sum_add_distrib, hp0, hb, zero_add]
  · have hlt : |((p i + b i : ℤ) : ℝ)| < (⌊R⌋ : ℝ) + (h : ℝ) + 1 := by
      rw [Int.cast_add, ← sub_add_cancel ((p i : ℝ) + (b i : ℝ)) (x i)]
      apply (abs_add_le _ _).trans_lt
      rw [show (p i : ℝ) + b i - x i = p i - (x i - b i) by ring]
      linarith [he i, hR i]
    have hlt' : |p i + b i| < ⌊R⌋ + (h : ℤ) + 1 := by exact_mod_cast hlt
    exact Int.le_of_lt_add_one hlt'

theorem SqCvParity.round (hp : SqCvParity v h) : SqCvRound v h := by
  rintro z ⟨b, hb⟩ ⟨x, hx, hR⟩
  obtain ⟨e, he, hbound⟩ := hp.roundReal z h b hb x hx hR
  refine ⟨e, he, fun i => ?_⟩
  have := hbound i
  rw [Int.floor_natCast] at this
  omega

end



section
open Finset

variable {ι : Type*} {V : Submodule ℝ (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ} {Λ u : ℝ} {a : ℕ}

theorem SqRdSame_refl (V : Submodule ℝ (ι → ℝ)) (n : ι → ℤ) : SqCvSame V n n := by
  simp only [SqCvSame, sub_self]
  exact V.zero_mem

theorem SqRdSame_symm {n m : ι → ℤ} (h : SqCvSame V n m) : SqCvSame V m n := by
  unfold SqCvSame at *
  convert V.neg_mem h using 1
  funext i
  simp

theorem SqRdSame_trans {n m k : ι → ℤ} (h : SqCvSame V n m) (g : SqCvSame V m k) :
    SqCvSame V n k := by
  unfold SqCvSame at *
  convert V.add_mem h g using 1
  funext i
  simp


def SqRdFamily (V : Submodule ℝ (ι → ℝ)) (S : Finset (ι → ℤ))
    (x : (ι → ℤ) → ι → ℝ) : Prop :=
  ∀ n ∈ S, x n ∈ SqCvCell V n ∧ ¬ SqCvSame V n 0 ∧
    ∀ m ∈ S, SqCvSame V n m → n = m

theorem SqRdFamily.mono (h : SqRdFamily V S x) {T} (hT : T ⊆ S) :
    SqRdFamily V T x := fun n hn =>
  ⟨(h n (hT hn)).1, (h n (hT hn)).2.1, fun m hm => (h n (hT hn)).2.2 m (hT hm)⟩

def SqRdGlobal (V : Submodule ℝ (ι → ℝ)) (N : ℕ) : Prop :=
  ∀ S x, SqRdFamily V S x → S.card ≤ N

theorem SqRdGlobal.cover {N} (h : SqRdGlobal V N) :
    ∃ S x, SqRdFamily V S x ∧ SqCvCover V S := by
  classical
  let P (k : ℕ) := ∃ S x, SqRdFamily V S x ∧ S.card = k
  have ht : ∃ k ∈ range (N+1), P k :=
    ⟨0, by simp, ∅, 0, by simp [SqRdFamily]⟩
  let T := (range (N+1)).filter P
  have ht' : T.Nonempty := by
    obtain ⟨k, hk, hp⟩ := ht
    exact ⟨k, mem_filter.mpr ⟨hk, hp⟩⟩
  obtain ⟨S, x, hx, hc⟩ := (mem_filter.mp (max'_mem T ht')).2
  refine ⟨S, x, hx, fun n hn => ?_⟩
  by_contra! hbad
  obtain ⟨y, hy, hv⟩ := hn
  let z := fun i => y i - (n i : ℝ)
  have hz : z ∈ SqCvCell V n := by
    refine ⟨?_, fun i => (hv i).le⟩
    simpa [z] using hy
  have hnS : n ∉ S := fun hn => hbad.2 n hn (SqRdSame_refl _ _)
  let x' := Function.update x n z
  have hf : SqRdFamily V (insert n S) x' := by
    intro m hm0
    rcases mem_insert.mp hm0 with rfl | hm
    · refine ⟨by simpa [x'] using hz, hbad.1, fun k hk he => ?_⟩
      rcases mem_insert.mp hk with rfl | hk
      · rfl
      · exact (hbad.2 k hk he).elim
    · have hmn : m ≠ n := ne_of_mem_of_not_mem hm hnS
      refine ⟨by simpa [x', hmn] using (hx m hm).1, (hx m hm).2.1, fun k hk he => ?_⟩
      rcases mem_insert.mp hk with rfl | hk
      · exact (hbad.2 m hm (SqRdSame_symm he)).elim
      · exact (hx m hm).2.2 k hk he
  have hg := h _ _ hf
  have hh : (insert n S).card ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hg), _, _, hf, rfl⟩
  have hb : (insert n S).card ≤ T.max' ht' := le_max' T _ hh
  rw [card_insert_of_notMem hnS, hc] at hb
  exact Nat.not_succ_le_self _ hb

variable [Fintype ι]

noncomputable def SqRdEnergy (Λ u : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, SqCvH Λ u (x i)

theorem SqRdFamily.minimize (h : SqRdFamily V S x) (Λ u : ℝ) :
    ∃ y, SqRdFamily V S y ∧
      ∀ n ∈ S, ∀ z ∈ SqCvCell V n, SqRdEnergy Λ u (y n) ≤ SqRdEnergy Λ u z := by
  have hc : Continuous (SqRdEnergy Λ u : (ι → ℝ) → ℝ) :=
    continuous_finsetSum _ (fun i _ => (SqCvH_continuous Λ u).comp (continuous_apply i))
  choose! y hy hmin using fun n hn => (SqCvCell_compact V n).exists_isMinOn
    ⟨x n, (h n hn).1⟩ hc.continuousOn
  exact ⟨y, fun n hn => ⟨hy n hn, (h n hn).2⟩, fun n hn => isMinOn_iff.mp (hmin n hn)⟩


theorem SqRd_weight {r e : ℝ} (hr : 1 ≤ r) (he : 2*r ≤ Real.exp (e/2)) :
    Real.exp (-e) ≤ 1/r - 1/(r+1) := by
  have hr0 : 0 < r := by linarith
  have hh : r*(r+1) ≤ Real.exp e := by
    rw [show e = (e/2)+(e/2) by ring, Real.exp_add]
    exact (by nlinarith : r*(r+1) ≤ (2*r)*(2*r)).trans (by gcongr)
  rw [Real.exp_neg, ← one_div, show 1/r - 1/(r+1) = 1/(r*(r+1)) by field_simp; ring]
  exact one_div_le_one_div_of_le (by positivity) hh

theorem SqRd_telescope {α : Type*} (p : α → ℝ) (s : Finset α)
    (h : ∀ t ⊆ s, ∀ i ∈ t, (∀ j ∈ t, p j ≤ p i) →
      2 * (t.card : ℝ) ≤ Real.exp (p i / 2)) :
    ∑ i ∈ s, Real.exp (-p i) ≤ 1 - 1/((s.card : ℝ)+1) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i, hi, hm⟩ := exists_max_image s p hs
    have hr : 1 ≤ (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
    have hw := SqRd_weight hr (h s (Subset.refl _) i hi hm)
    have ht := ih _ (erase_ssubset hi) (fun t hts => h t (hts.trans (erase_subset _ _)))
    rw [← add_sum_erase _ _ hi]
    have hc : ((s.erase i).card : ℝ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hi
    rw [hc] at ht
    linarith

def SqRdCounts (V : Submodule ℝ (ι → ℝ)) (Λ u : ℝ) (a : ℕ) : Prop :=
  ∀ (S : Finset (ι → ℤ)) x, SqRdFamily V S x → S.Nonempty →
    ∀ E : ℝ, (∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) →
      2 * (S.card : ℝ) ≤ Real.exp ((a : ℝ) * E / 2)

theorem SqRd_test {N : ℕ} (ht : SqRdGlobal V N) (hc : SqRdCounts V Λ u a) :
    ∃ S E, SqCvTest V Λ u a S E := by
  obtain ⟨S, x, hx, hcov⟩ := ht.cover
  obtain ⟨y, hy, hmin⟩ := hx.minimize Λ u
  refine ⟨S, fun n => SqRdEnergy Λ u (y n), hcov, hmin, ?_⟩
  simp only [neg_mul]
  have hs := SqRd_telescope (fun n => (a : ℝ) * SqRdEnergy Λ u (y n)) S (by
    intro T hT n hn hm
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨j, hj, hj'⟩ := exists_max_image T (fun i => SqRdEnergy Λ u (y i)) ⟨n, hn⟩
      simpa using hc _ _ (hy.mono hT) ⟨n, hn⟩ _ hj'
    · have ha' : 0 < (a : ℝ) := by positivity
      exact hc _ _ (hy.mono hT) ⟨n, hn⟩ _ (fun j hj => le_of_mul_le_mul_left (hm j hj) ha'))
  exact hs.trans_lt (sub_lt_self _ (by positivity))

theorem SqRd_round {κ : Type*} [Fintype κ] {N : ℕ}
    (v : ι → κ → ℤ) (ht : SqRdGlobal (SqCvSpace v) N)
    (hc : SqRdCounts (SqCvSpace v) Λ u a)
    (hp : ∀ S E, SqCvTest (SqCvSpace v) Λ u a S E → SqCvParity v a) :
    SqCvRound v a := by
  obtain ⟨S, E, h⟩ := SqRd_test ht hc
  exact (hp S E h).round

end



section
open Finset

def SqRdInterval (U : ℕ) : Finset ℤ := Icc (-(U : ℤ)) U

theorem SqRdInterval_mem (U : ℕ) (z : ℤ) : z ∈ SqRdInterval U ↔ |z| ≤ U :=
  mem_Icc.trans abs_le.symm

theorem SqRdInterval_card (U : ℕ) : (SqRdInterval U).card = 2*U+1 := by
  rw [SqRdInterval, Int.card_Icc]
  omega

variable {ι : Type*}

noncomputable def SqRdAtom {U : ℕ} (a : Option (ι × ↥(SqRdInterval U))) (i : ι) : ℤ := by
  classical
  exact match a with
    | none => 0
    | some (j,b) => if i = j then b.val else 0

theorem SqRd_repr (z : ι → ℤ) (F : Finset ι) (k U : ℕ) (hk : F.card ≤ k)
    (hz : ∀ i ∉ F, z i = 0) (hu : ∀ i, |z i| ≤ U) :
    ∃ f : Fin k → Option (ι × ↥(SqRdInterval U)), ∀ i, ∑ j, SqRdAtom (f j) i = z i := by
  classical
  induction F using Finset.induction_on generalizing z k with
  | empty => exact ⟨fun _ => none, fun i => by simp [SqRdAtom, hz i (by simp)]⟩
  | @insert j F hj ih =>
    rw [card_insert_of_notMem hj] at hk
    cases k with
    | zero => omega
    | succ k =>
      let y : ι → ℤ := fun i => if i = j then 0 else z i
      obtain ⟨f, hf⟩ := ih y k (by omega)
        (fun i hi => by
          by_cases h : i = j
          · simp [y, h]
          · simp [y, h, hz i (by simp [h, hi])]) (fun i => by
          by_cases h : i = j
          · simp [y, h]
          · simp [y, h, hu i])
      let a : Option (ι × ↥(SqRdInterval U)) := some (j, ⟨z j, (SqRdInterval_mem _ _).mpr (hu j)⟩)
      refine ⟨Fin.cons a f, fun i => ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hf]
      by_cases h : i = j <;> simp [SqRdAtom, a, y, h]

variable [Fintype ι]

noncomputable def SqRdSparse (ι : Type*) [Fintype ι] (k U : ℕ) : Finset (ι → ℤ) := by
  classical
  exact univ.image (fun f : Fin k → Option (ι × ↥(SqRdInterval U)) =>
    fun i => ∑ j, SqRdAtom (f j) i)

theorem SqRdSparse_mem (z : ι → ℤ) (F : Finset ι) {k U : ℕ} (hk : F.card ≤ k)
    (hz : ∀ i ∉ F, z i = 0) (hu : ∀ i, |z i| ≤ U) :
    z ∈ SqRdSparse ι k U := by
  classical
  obtain ⟨f, hf⟩ := SqRd_repr z F k U hk hz hu
  exact mem_image.mpr ⟨f, mem_univ _, funext hf⟩

theorem SqRdSparse_card (k U : ℕ) :
    (SqRdSparse ι k U).card ≤ (Fintype.card ι * (2*U+1)+1)^k := by
  classical
  unfold SqRdSparse
  apply card_image_le.trans
  simp [Fintype.card_option, SqRdInterval_card]

theorem SqRd_floor_price (b : ℕ) {y P : ℝ} (hb : 0 < b) (hy : 0 ≤ y)
    (hP : (b : ℝ) ≤ Real.exp P) : ((b^⌊y⌋₊ : ℕ) : ℝ) ≤ Real.exp (P*y) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hp := Real.exp_le_exp.mp (by simpa using hb'.trans hP : Real.exp 0 ≤ Real.exp P)
  rw [Nat.cast_pow]
  calc
    _ ≤ Real.exp P ^ ⌊y⌋₊ := by gcongr
    _ = Real.exp (P * ⌊y⌋₊) := by rw [mul_comm, Real.exp_nat_mul]
    _ ≤ _ := by gcongr; exact Nat.floor_le hy

variable {V : Submodule ℝ (ι → ℝ)} {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ}
  {Λ u L A E P : ℝ} {a U : ℕ}


def SqRdLow (V : Submodule ℝ (ι → ℝ)) (Λ u L A : ℝ) (U : ℕ) : Prop :=
  ∀ (n : ι → ℤ) (y : ι → ℝ), y ∈ SqCvCell V n → ¬ SqCvSame V n 0 →
    SqRdEnergy Λ u y ≤ L → ∃ (e : ι → ℤ) (F : Finset ι), SqCvSame V n e ∧
      (F.card : ℝ) ≤ A * SqRdEnergy Λ u y ∧ (∀ i ∉ F, e i = 0) ∧ (∀ i, |e i| ≤ U)

theorem SqRdLow.count (hl : SqRdLow V Λ u L A U) (hA : 0 ≤ A)
    (hf : SqRdFamily V S x) (hS : S.Nonempty)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) (he : E ≤ L) :
    1 ≤ A * E ∧ S.card ≤ (Fintype.card ι * (2*U+1)+1)^⌊A*E⌋₊ := by
  classical
  choose! e F hfe hfc hzero hbound using fun n hn =>
    hl n (x n) (hf n hn).1 (hf n hn).2.1 ((hE n hn).trans he)
  have hc : ∀ n ∈ S, ((F n).card : ℝ) ≤ A*E := fun n hn =>
    (hfc n hn).trans (mul_le_mul_of_nonneg_left (hE n hn) hA)
  constructor
  · obtain ⟨n, hn⟩ := hS
    have hne : (F n).Nonempty := by
      by_contra hb
      have hh : e n = 0 := funext (fun i => hzero n hn i (fun hi => hb ⟨i,hi⟩))
      exact (hf n hn).2.1 (hh ▸ hfe n hn)
    exact le_trans (by exact_mod_cast card_pos.mpr hne : (1:ℝ) ≤ (F n).card) (hc n hn)
  · refine le_trans (card_le_card_of_injOn e ?_ ?_) (SqRdSparse_card (ι := ι) ⌊A*E⌋₊ U)
    · exact fun n hn => SqRdSparse_mem (e n) (F n) (Nat.le_floor (hc n hn))
        (hzero n hn) (hbound n hn)
    · intro n hn m hm heq
      exact (hf n hn).2.2 m hm (SqRdSame_trans (hfe n hn)
        (SqRdSame_symm (by rw [heq]; exact hfe m hm)))

theorem SqRdLow.price (hl : SqRdLow V Λ u L A U) (hA : 0 ≤ A)
    (hP : ((Fintype.card ι * (2*U+1)+1 : ℕ) : ℝ) ≤ Real.exp P)
    (hparam : (1+P)*A ≤ (a:ℝ)/2) (hf : SqRdFamily V S x) (hS : S.Nonempty)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) (he : E ≤ L) :
    2 * (S.card : ℝ) ≤ Real.exp ((a:ℝ) * E / 2) := by
  obtain ⟨hgap, hc⟩ := hl.count hA hf hS hE he
  have hpos : 0 ≤ E := by by_contra! h; nlinarith
  have h1 : (2:ℝ) ≤ Real.exp (A*E) := by linarith [Real.add_one_le_exp (A*E)]
  have h2 := SqRd_floor_price _ (Nat.succ_pos _) (zero_le_one.trans hgap) hP
  calc
    _ ≤ Real.exp (A*E) * Real.exp (P*(A*E)) :=
      mul_le_mul h1 (le_trans (Nat.cast_le.mpr hc) h2) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hparam hpos]

end



section
open Finset

variable {α β : Type*} {s : Finset α} {P Q : Finset α → Prop} {N M : ℕ}


def SqRdSplit (s : Finset α) (N : ℕ) (P : Finset α → Prop) : Prop :=
  ∀ K : ℕ, (∀ t ⊆ s, t.Nonempty → P t → t.card ≤ K) → s.card ≤ N*K

theorem SqRdSplit.one (h : P s) : SqRdSplit s 1 P := by
  intro K hk
  rw [one_mul]
  rcases s.eq_empty_or_nonempty with he | hn
  · simp [he]
  · exact hk s (Subset.refl _) hn h

theorem SqRdSplit.mono (h : SqRdSplit s N P) (hNM : N ≤ M) :
    SqRdSplit s M P := fun K hk => (h K hk).trans (Nat.mul_le_mul_right _ hNM)

theorem SqRdSplit.map (h : SqRdSplit s N P) (hp : ∀ t ⊆ s, t.Nonempty → P t → Q t) :
    SqRdSplit s N Q := fun K hk => h K (fun t ht hn hP => hk t ht hn (hp t ht hn hP))

theorem SqRdSplit.refine (h : SqRdSplit s N P)
    (hp : ∀ t ⊆ s, t.Nonempty → P t → SqRdSplit t M Q) :
    SqRdSplit s (N*M) Q := by
  intro K hk
  rw [Nat.mul_assoc]
  exact h _ (fun t ht hn hP => hp t ht hn hP K (fun u hu => hk u (hu.trans ht)))

theorem SqRdSplit.code (c : α → β) (B : Finset β) (hc : ∀ i ∈ s, c i ∈ B)
    (h : ∀ t ⊆ s, t.Nonempty → (∀ i ∈ t, ∀ j ∈ t, c i = c j) → P t) :
    SqRdSplit s B.card P := by
  classical
  intro K hk
  rw [Nat.mul_comm]
  apply card_le_mul_card_image_of_maps_to (f := c) (fun _ hi => hc _ hi)
  intro b _
  rcases (s.filter (fun i => c i = b)).eq_empty_or_nonempty with he | hn
  · simp [he]
  · exact hk _ (filter_subset _ _) hn (h _ (filter_subset _ _) hn
      (fun _ hi _ hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))

theorem SqRdSplit.finite [Fintype β] (c : α → β)
    (h : ∀ t ⊆ s, t.Nonempty → (∀ i ∈ t, ∀ j ∈ t, c i = c j) → P t) :
    SqRdSplit s (Fintype.card β) P := by
  simpa only [card_univ] using SqRdSplit.code c univ (s := s) (fun _ _ => mem_univ _) h

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ} {Λ u E : ℝ} {k U : ℕ}



def SqRdCluster (V : Submodule ℝ (ι → ℝ)) (x : (ι → ℤ) → ι → ℝ)
    (k U : ℕ) (S : Finset (ι → ℤ)) : Prop :=
  ∀ n ∈ S, ∀ m ∈ S, ∃ (d : ι → ℤ) (F : Finset ι), SqCvSame V n (m+d) ∧
    F.card ≤ k ∧ (∀ i, |d i| ≤ U) ∧ ∀ i ∉ F, |x n i - x m i + (d i : ℝ)| < 1/10

noncomputable def SqRdEdge (y : ι → ℝ) : Finset ι :=
  univ.filter (fun i => 2/5 ≤ |y i|)

theorem SqRdEdge_card (hΛ : 0 < Λ) (hu : 0 ≤ u) (y : ι → ℝ) :
    ((SqRdEdge y).card : ℝ) ≤ 25 * SqRdEnergy Λ u y := by
  have he : ∀ i ∈ SqRdEdge y, (1:ℝ) ≤ 25 * SqCvH Λ u (y i) := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    have hb : ((2:ℝ)/5)^2 ≤ |y i|^2 := by gcongr
    rw [sq_abs] at hb
    linarith [SqCvH_quad hΛ hu (y i)]
  have hs := sum_le_sum he
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => SqCvH_nonneg hΛ hu (y i)))
    (by norm_num))

noncomputable def SqRdBoundary (G : Finset ι) : Finset (ι → ℤ) := by
  classical
  exact univ.image (fun f : ↥G → ↥(SqRdInterval 1) =>
    fun i => if h : i ∈ G then (f ⟨i,h⟩).val else 0)

theorem SqRdBoundary_card (G : Finset ι) : (SqRdBoundary G).card ≤ 3^G.card := by
  classical
  unfold SqRdBoundary
  apply card_image_le.trans
  simp [SqRdInterval_card]

theorem SqRdBoundary_mem (G : Finset ι) (b : ι → ℤ)
    (h1 : ∀ i, |b i| ≤ 1) (h2 : ∀ i ∉ G, b i = 0) : b ∈ SqRdBoundary G := by
  classical
  let f : ↥G → ↥(SqRdInterval 1) := fun i =>
    ⟨b i.val, (SqRdInterval_mem _ _).mpr (by simpa using h1 i.val)⟩
  refine mem_image.mpr ⟨f, mem_univ _, funext (fun i => ?_)⟩
  by_cases h : i ∈ G
  · simp [f, h]
  · simp [h, h2 i h]

omit [Fintype ι] in
theorem SqRd_rounding_digit {v w : ℝ} {z : ℤ} (hv : |v| ≤ 1/2) (hw : |w| ≤ 1/2)
    (hd : |v-w+z| < 1/10) : |z| ≤ 1 ∧ (|w| < 2/5 → z = 0) := by
  have h := abs_lt.mp hd
  have h1 : (-(2:ℝ) < z ∧ (z:ℝ) < 2) := by
    constructor <;> linarith [abs_le.mp hv, abs_le.mp hw]
  have h1' : -2 < z ∧ z < 2 := by exact_mod_cast h1
  refine ⟨abs_le.mpr (by omega), fun hw' => ?_⟩
  have h2 : (-(1:ℝ) < z ∧ (z:ℝ) < 1) := by
    constructor <;> linarith [abs_le.mp hv, abs_lt.mp hw']
  have h2' : -1 < z ∧ z < 1 := by exact_mod_cast h2
  omega

theorem SqRd_digit_code {n m : ι → ℤ} {F : Finset ι} {d : ι → ℤ}
    (hn : x n ∈ SqCvCell V n) (hm : x m ∈ SqCvCell V m) (hk : F.card ≤ k)
    (hu : ∀ i, |d i| ≤ U) (hd : ∀ i ∉ F, |x n i - x m i + (d i : ℝ)| < 1/10) :
    ∃ b ∈ SqRdBoundary (SqRdEdge (x m)), ∃ e ∈ SqRdSparse ι k U, d = b+e := by
  classical
  let b := fun i => if i ∈ F then 0 else d i
  let e := fun i => if i ∈ F then d i else 0
  have hb : b ∈ SqRdBoundary (SqRdEdge (x m)) := by
    apply SqRdBoundary_mem
    · intro i
      by_cases hi : i ∈ F
      · simp [b,hi]
      · simpa [b, hi] using (SqRd_rounding_digit (hn.2 i) (hm.2 i) (hd i hi)).1
    · intro i hi
      have hh : |x m i| < 2/5 := lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
      by_cases h : i ∈ F
      · simp [b,h]
      · simp [b,h,(SqRd_rounding_digit (hn.2 i) (hm.2 i) (hd i h)).2 hh]
  have he : e ∈ SqRdSparse ι k U := by
    refine SqRdSparse_mem e F hk (fun i hi => by simp [e,hi]) (fun i => ?_)
    by_cases hi : i ∈ F <;> simp [e,hi,hu i]
  refine ⟨b,hb,e,he,funext (fun i => ?_)⟩
  by_cases hi : i ∈ F <;> simp [b,e,hi]

theorem SqRdCluster.count (hΛ : 0 < Λ) (hu : 0 ≤ u) (hf : SqRdFamily V S x)
    (hS : S.Nonempty) (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E)
    (hc : SqRdCluster V x k U S) :
    S.card ≤ 3^⌊25*E⌋₊ * (Fintype.card ι * (2*U+1)+1)^k := by
  classical
  obtain ⟨m, hm⟩ := hS
  have he := (SqRdEdge_card hΛ hu (x m)).trans
    (mul_le_mul_of_nonneg_left (hE m hm) (by norm_num))
  let G := SqRdEdge (x m)
  let B := SqRdBoundary G
  let D := SqRdSparse ι k U
  have hw : ∀ n ∈ S, ∃ p ∈ B ×ˢ D, SqCvSame V n (m+(p.1+p.2)) := by
    intro n hn
    obtain ⟨d,F,hs,hk,hb,hd⟩ := hc n hn m hm
    obtain ⟨b,hB,e,hD,rfl⟩ := SqRd_digit_code (hf n hn).1 (hf m hm).1 hk hb hd
    exact ⟨(b,e), mem_product.mpr ⟨hB,hD⟩, hs⟩
  choose! p hp hs using hw
  have hct : S.card ≤ (B ×ˢ D).card := by
    refine card_le_card_of_injOn p (fun n hn => hp n hn) ?_
    intro n hn l hl hpl
    exact (hf n hn).2.2 l hl (SqRdSame_trans (hs n hn)
      (SqRdSame_symm (by rw [hpl]; exact hs l hl)))
  rw [card_product] at hct
  exact hct.trans (Nat.mul_le_mul ((SqRdBoundary_card G).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_floor he))) (SqRdSparse_card _ _))

theorem SqRd_local_count (hΛ : 0 < Λ) (hu : 0 ≤ u) (hf : SqRdFamily V S x)
    (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E)
    (hc : SqRdSplit S N (SqRdCluster V x k U)) :
    S.card ≤ N * (3^⌊25*E⌋₊ * (Fintype.card ι * (2*U+1)+1)^k) :=
  hc _ fun _ ht hT hcl => hcl.count hΛ hu (hf.mono ht) hT (fun n hn => hE n (ht hn))

end



section
open Finset

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ} {Λ u L H A E W P : ℝ} {N a U : ℕ}

def SqRdMiddle (V : Submodule ℝ (ι → ℝ)) (Λ u L H A W : ℝ) (U : ℕ) : Prop :=
  ∀ E, L < E → E < H → ∀ S x, SqRdFamily V S x →
    (∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E) →
      ∃ N : ℕ, (N:ℝ) ≤ Real.exp (W*E) ∧ SqRdSplit S N (SqRdCluster V x ⌊A*E⌋₊ U)

theorem SqRd_middle_price (hΛ : 0 < Λ) (hu : 0 ≤ u) (hA : 0 ≤ A) (he : 1 ≤ E)
    (hP : ((Fintype.card ι * (2*U+1)+1 : ℕ) : ℝ) ≤ Real.exp P)
    (hW : (N:ℝ) ≤ Real.exp (W*E)) (hparam : 51 + W + P*A ≤ (a:ℝ)/2)
    (hf : SqRdFamily V S x) (hE : ∀ n ∈ S, SqRdEnergy Λ u (x n) ≤ E)
    (hc : SqRdSplit S N (SqRdCluster V x ⌊A*E⌋₊ U)) :
    2 * (S.card : ℝ) ≤ Real.exp ((a:ℝ) * E / 2) := by
  have he0 : 0 ≤ E := zero_le_one.trans he
  have hp3 : ((3:ℕ):ℝ) ≤ Real.exp 2 := by norm_num; linarith [Real.add_one_le_exp 2]
  have h2 : (2:ℝ) ≤ Real.exp E := by linarith [Real.add_one_le_exp E]
  have h3 := SqRd_floor_price _ (by decide : 0 < 3) (y := 25*E) (by positivity) hp3
  have h4 := SqRd_floor_price _ (Nat.succ_pos _) (mul_nonneg hA he0) hP
  have hcount := Nat.cast_le (α := ℝ) |>.mpr (SqRd_local_count hΛ hu hf hE hc)
  rw [Nat.cast_mul, Nat.cast_mul] at hcount
  calc
    _ ≤ Real.exp E * (Real.exp (W*E) * (Real.exp (2*(25*E)) * Real.exp (P*(A*E)))) := by
      exact mul_le_mul h2 (hcount.trans
        (mul_le_mul hW (mul_le_mul h3 h4 (by positivity) (by positivity))
          (by positivity) (by positivity))) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_right hparam he0]

theorem SqRd_counts (hΛ : 0 < Λ) (hu : 0 ≤ u) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hP : ((Fintype.card ι * (2*U+1)+1 : ℕ) : ℝ) ≤ Real.exp P)
    (hlp : (1+P)*A ≤ (a:ℝ)/2) (hmp : 51 + W + P*A ≤ (a:ℝ)/2)
    (hhp : 2 * (N:ℝ) ≤ Real.exp ((a:ℝ) * H / 2))
    (hl : SqRdLow V Λ u L A U) (hm : SqRdMiddle V Λ u L H A W U)
    (ht : SqRdGlobal V N) : SqRdCounts V Λ u a := by
  intro S x hf hS E hE
  rcases le_or_gt E L with he | he
  · exact hl.price hA hP hlp hf hS hE he
  rcases le_or_gt H E with hh | hh
  · calc
      _ ≤ 2 * (N:ℝ) := by gcongr; exact ht _ _ hf
      _ ≤ _ := hhp.trans (by gcongr)
  obtain ⟨B,hB,hc⟩ := hm E he hh _ _ hf hE
  exact SqRd_middle_price hΛ hu hA (hL.trans he.le) hP hB hmp hf hE hc

theorem SqRd_test_of_three (hΛ : 0 < Λ) (hu : 0 ≤ u) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hP : ((Fintype.card ι * (2*U+1)+1 : ℕ) : ℝ) ≤ Real.exp P)
    (hlp : (1+P)*A ≤ (a:ℝ)/2) (hmp : 51 + W + P*A ≤ (a:ℝ)/2)
    (hhp : 2 * (N:ℝ) ≤ Real.exp ((a:ℝ) * H / 2))
    (hl : SqRdLow V Λ u L A U) (hm : SqRdMiddle V Λ u L H A W U)
    (ht : SqRdGlobal V N) : ∃ S E, SqCvTest V Λ u a S E :=
  SqRd_test ht (SqRd_counts hΛ hu hA hL hP hlp hmp hhp hl hm ht)

theorem SqRd_round_of_three {κ : Type*} [Fintype κ] (v : ι → κ → ℤ)
    (hΛ : 0 < Λ) (hu : 0 ≤ u) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hP : ((Fintype.card ι * (2*U+1)+1 : ℕ) : ℝ) ≤ Real.exp P)
    (hlp : (1+P)*A ≤ (a:ℝ)/2) (hmp : 51 + W + P*A ≤ (a:ℝ)/2)
    (hhp : 2 * (N:ℝ) ≤ Real.exp ((a:ℝ) * H / 2))
    (hl : SqRdLow (SqCvSpace v) Λ u L A U)
    (hm : SqRdMiddle (SqCvSpace v) Λ u L H A W U)
    (ht : SqRdGlobal (SqCvSpace v) N)
    (hp : ∀ S E, SqCvTest (SqCvSpace v) Λ u a S E → SqCvRound v a) :
    SqCvRound v a := by
  obtain ⟨S, E, hs⟩ := SqRd_test_of_three hΛ hu hA hL hP hlp hmp hhp hl hm ht
  exact hp S E hs



theorem SqRd_rate {B C : ℝ} (hA : 0 ≤ A) (hΛ : 0 < Λ)
    (hs : (1+P)*A ≤ C*B*a/Λ) (hw : W ≤ 1+C*B*a/Λ)
    (hgain : 8*C*B ≤ Λ) (ha : 208 ≤ (a:ℝ)) :
    (1+P)*A ≤ (a:ℝ)/2 ∧ 51+W+P*A ≤ (a:ℝ)/2 := by
  have hb : C*B*a/Λ ≤ (a:ℝ)/8 := (div_le_iff₀ hΛ).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hgain (Nat.cast_nonneg (α := ℝ) a)])
  constructor <;> linarith

end
