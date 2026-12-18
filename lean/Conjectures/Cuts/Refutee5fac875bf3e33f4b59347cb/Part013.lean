import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part012

section
open Finset

variable {ι X : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {Λ u L A c θ : ℝ} {f U : ℕ} {hi main off : X → ι → ℝ} {cost : X → ℝ}

theorem SqRd_low_of_tag
    (hΛ : 0 < Λ) (hu : 0 < u) (hθ : 0 ≤ θ)
    (hcut : 5*L ≤ (f : ℝ)*(u/Λ)^2) (hpoint : θ*(5*L) ≤ (1/12 : ℝ)^2)
    (hs : SqTgSparse V f (4*L))
    (hr : ∀ y ∈ V, SqTgDeloc univ f (1/100) y)
    (hsp : SqTgSplit V hi cost c θ)
    (hb : ∀ p : X, c*cost p ≤ 5*L →
      (∀ i, |hi p i - main p i| ≤ 1/12) ∧
      SqTgEnergy univ (fun i => main p i + off p i - hi p i) ≤ c*cost p/25)
    (hP : SqTgCross main off cost c Λ L A) (hU : 20*L ≤ (U:ℝ)^2) :
    SqRdLow V Λ u L A U := by
  intro n x hx _ hL
  obtain ⟨e, he, hf, he'⟩ := SqTgRound_low hΛ hu hθ hcut hpoint hs hr hsp hb hP hx rfl hL
  refine ⟨e, univ.filter (fun i => e i ≠ 0), he, hf, fun i hi => ?_, fun i => ?_⟩
  · exact not_not.mp fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  · have hb' : (e i : ℝ)^2 ≤ (U:ℝ)^2 :=
      (single_le_sum (f := fun j => (e j : ℝ)^2) (fun j _ => sq_nonneg _) (mem_univ i)).trans
        (he'.trans hU)
    have ht := (sq_le_sq.mp hb').trans_eq (abs_of_nonneg (Nat.cast_nonneg _))
    exact_mod_cast ht

end



section
open Finset

variable {ι κ σ α : Type*} {V₀ V : Submodule ℝ (ι → ℝ)}
  {D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)}
  {S : Finset (ι → ℤ)} {x : (ι → ℤ) → ι → ℝ}

theorem SqRdSplit.of_cover {s : Finset α} {P : Finset α → Prop}
    {N : ℕ} {R : α → α → Prop} (hc : SqAnCover N (fun i j : ↥s => R i j))
    (h : ∀ t ⊆ s, t.Nonempty → (∀ i ∈ t, ∀ j ∈ t, R i j) → P t) :
    SqRdSplit s N P := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · intro K _
    simp
  obtain ⟨i, hi⟩ := hs
  obtain ⟨c, hcode⟩ := hc
  let f (z : α) := if hz : z ∈ s then c ⟨z,hz⟩ else c ⟨i,hi⟩
  rw [← Fintype.card_fin N]
  refine SqRdSplit.finite f (fun t ht hne he => h _ ht hne (fun a ha b hb => ?_))
  exact hcode ⟨a,ht ha⟩ ⟨b,ht hb⟩ (by simpa [f,ht ha,ht hb] using he a ha b hb)

theorem SqRd_mod_int {r s : ℝ} (h : SqAnMod r = SqAnMod s) :
    ∃ z : ℤ, r = s + z := by
  obtain ⟨z, hz⟩ := SqAnMod_zero.mp (show SqAnMod (r-s) = 0 by rw [map_sub, h, sub_self])
  exact ⟨z,by linarith⟩

theorem SqRd_mod_eq {r s : ℝ} (h : SqAnMod r = SqAnMod s) (hclose : |r-s| < 1) :
    r = s := by
  obtain ⟨z, hz⟩ := SqAnMod_zero.mp (show SqAnMod (r-s) = 0 by rw [map_sub, h, sub_self])
  rw [hz] at hclose
  have hh : |z| < 1 := by exact_mod_cast hclose
  have : z = 0 := by have := abs_lt.mp hh; omega
  rw [this, Int.cast_zero] at hz
  exact sub_eq_zero.mp hz

theorem SqRd_mod_eval [Fintype κ] (A : ι → κ → ℤ) {a b : κ → ℝ}
    (h : ∀ j, SqAnMod (a j) = SqAnMod (b j)) (i : ι) :
    SqAnMod (SqCvEval A a i) = SqAnMod (SqCvEval A b i) := by
  change SqAnMod (∑ j, (A i j : ℝ) * a j) = SqAnMod (∑ j, (A i j : ℝ) * b j)
  simp only [map_sum, SqAnMod_zsmul, h]

theorem SqRd_mod_cell {n : ι → ℤ} {r : ι → ℝ} (hr : r ∈ SqCvCell V n) :
    ∃ y ∈ V, ∀ i, SqAnMod (r i) = SqAnMod (y i) := by
  refine ⟨_,hr.1,fun i => ?_⟩
  rw [map_add, show SqAnMod (n i) = 0 from SqAnMod_zero.mpr ⟨_,rfl⟩, add_zero]

theorem SqRd_cell_jump {n m : ι → ℤ} {r s v : ι → ℝ}
    (hr : r ∈ SqCvCell V n) (hs : s ∈ SqCvCell V m)
    (hv : v ∈ V) (hc : ∀ i, SqAnMod (r i - s i) = SqAnMod (v i)) :
    ∃ d : ι → ℤ, SqCvSame V n (m+d) ∧ ∀ i, r i - s i + d i = v i := by
  choose d hd using fun i => SqRd_mod_int (hc i).symm
  refine ⟨d, ?_, fun i => (hd i).symm⟩
  unfold SqCvSame
  convert V.sub_mem (V.sub_mem hr.1 hs.1) hv using 1
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add, hd]
  ring

theorem SqRd_cell_eq {n m : ι → ℤ} {r s v : ι → ℝ}
    (hr : r ∈ SqCvCell V n) (hs : s ∈ SqCvCell V m)
    (hv : v ∈ V) (hc : ∀ i, SqAnMod (r i - s i) = SqAnMod (v i))
    (he : ∀ i, |r i - s i| ≤ 1/2) (hb : ∀ i, |v i| < 1/2) :
    SqCvSame V n m := by
  have hv' : (r-s) ∈ V := by
    have hh : r-s = v := funext (fun i => SqRd_mod_eq (hc i)
      ((abs_sub (r i - s i) _).trans_lt (by linarith [he i, hb i])))
    rwa [hh]
  unfold SqCvSame
  convert V.sub_mem (V.sub_mem hr.1 hs.1) hv' using 1
  funext i
  simp only [Pi.sub_apply]
  ring


def SqRdMeshBound (D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) (δ ε : ℝ) : Prop :=
  ∀ y, (∀ j, |y j| ≤ δ) → ∀ i, |D y i| ≤ ε

theorem SqRdMeshBound.diff {δ ε : ℝ} (h : SqRdMeshBound D δ ε) {b c : σ → ℝ}
    (hbc : ∀ j, |b j - c j| ≤ δ) (i : ι) : |D b i - D c i| ≤ ε := by
  simpa only [map_sub, Pi.sub_apply] using h (b-c) hbc i

theorem SqRdMeshBound.of_rows [Fintype σ] {δ ε : ℝ} (A : ι → σ → ℝ)
    (hA : ∀ y i, D y i = ∑ j, A i j * y j)
    (hcost : ∀ i, (∑ j, |A i j|)*δ ≤ ε) : SqRdMeshBound D δ ε := by
  intro y hy i
  rw [hA]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (hcost i)
  rw [sum_mul]
  exact sum_le_sum (fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _))

theorem SqRdMeshBound.of_eval [Fintype σ] {δ ε : ℝ} (A : ι → σ → ℤ)
    (hcost : ∀ i, (∑ j, |(A i j : ℝ)|)*δ ≤ ε) : SqRdMeshBound (SqCvEval A) δ ε :=
  SqRdMeshBound.of_rows (fun i j => A i j) (fun _ _ => rfl) hcost


def SqRdShear (V₀ V : Submodule ℝ (ι → ℝ)) (D : (σ → ℝ) →ₗ[ℝ] (ι → ℝ)) : Prop :=
  V₀ ≤ V ∧ (∀ b, D b ∈ V) ∧ ∀ z ∈ V, ∃ (y : ι → ℝ) (b : σ → ℝ), y ∈ V₀ ∧
    (∀ j, 0 ≤ b j ∧ b j < 1) ∧ ∀ i, SqAnMod (z i) = SqAnMod (y i + D b i)

theorem SqRdShear.of_tags [Fintype σ] (tags : ι → σ → ℤ) (hv : V₀ ≤ V)
    (ht : ∀ b, SqCvEval tags b ∈ V)
    (hd : ∀ b, SqCvEval tags b - D b ∈ V₀)
    (hrep : ∀ z ∈ V, ∃ b, z - SqCvEval tags b ∈ V₀) : SqRdShear V₀ V D := by
  refine ⟨hv, fun b => ?_, fun z hz => ?_⟩
  · simpa using V.sub_mem (ht b) (hv (hd b))
  obtain ⟨b, hb⟩ := hrep z hz
  let c : σ → ℝ := fun j => b j - (⌊b j⌋ : ℝ)
  let a := SqCvEval tags
  refine ⟨z - a b + (a c - D c), c, V₀.add_mem hb (hd c), fun j => ?_, fun i => ?_⟩
  · exact ⟨sub_nonneg.mpr (Int.floor_le _), by dsimp only [c]; linarith [Int.lt_floor_add_one (b j)]⟩
  · have hm : SqAnMod (a b i) = SqAnMod (a c i) := SqRd_mod_eval _ (fun j => by
      have hz' : SqAnMod (⌊b j⌋ : ℝ) = 0 := SqAnMod_zero.mpr ⟨_,rfl⟩
      simp only [c,map_sub,hz',sub_zero]) _
    simp only [Pi.add_apply, Pi.sub_apply, map_add, map_sub, hm]
    abel

def SqRdTagBox (V₀ V : Submodule ℝ (ι → ℝ)) (x : (ι → ℤ) → ι → ℝ) (ε : ℝ)
    (S : Finset (ι → ℤ)) : Prop :=
  ∃ (y z : (ι → ℤ) → ι → ℝ),
    (∀ n ∈ S, y n ∈ V₀ ∧ z n ∈ V ∧
      ∀ i, SqAnMod (x n i) = SqAnMod (y n i + z n i)) ∧
    ∀ n ∈ S, ∀ m ∈ S, ∀ i, |z n i - z m i| ≤ ε

theorem SqRdShear.split [Fintype σ] (h : SqRdShear V₀ V D) {N : ℕ} {δ ε : ℝ}
    (hf : SqRdFamily V S x) (hδ : 0 < δ) (hn : 1 ≤ N*δ)
    (hc : SqRdMeshBound D δ ε) :
    SqRdSplit S (N^Fintype.card σ) (SqRdTagBox V₀ V x ε) := by
  have hh : ∀ n ∈ S, ∃ (y : ι → ℝ) (b : σ → ℝ), y ∈ V₀ ∧
      (∀ j, 0 ≤ b j ∧ b j < 1) ∧ ∀ i, SqAnMod (x n i) = SqAnMod (y i + D b i) := by
    intro n hn
    obtain ⟨v,hv,hm⟩ := SqRd_mod_cell (hf n hn).1
    obtain ⟨y,b,hy,hb,he⟩ := h.2.2 v hv
    exact ⟨y,b,hy,hb,fun i => (hm i).trans (he i)⟩
  choose! y b hy hb he using hh
  have cov : SqAnCover (N^Fintype.card σ) (fun n m : ↥S =>
      ∀ j, |b n j - b m j| ≤ δ) := by
    apply SqAnCover_vector (r := fun j (n m : ↥S) => |b n j - b m j| ≤ δ)
    intro j
    exact SqAnCover_interval (fun n : ↥S => b n j) (a := 0) hδ (fun n =>
      ⟨(hb _ n.prop j).1, by linarith [(hb _ n.prop j).2]⟩)
  refine SqRdSplit.of_cover (R := fun n m => ∀ j, |b n j - b m j| ≤ δ) cov ?_
  intro T ht _ hs
  exact ⟨y, fun n => D (b n), fun n hnt =>
      ⟨hy n (ht hnt), h.2.1 _, he n (ht hnt)⟩,
    fun n hnt m hmt => hc.diff (hs n hnt m hmt)⟩

end



section
open Finset
variable {ι Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {r : ℕ} {u : ι → Γ} {A : E →ₗ[ℝ] (Γ →+ ℝ)}
  {v : Fin r → E} {n : Fin r → ι → ℤ} {S R : Finset ι}
  {L Λ a D : ℝ} {b : SqTgParams} {p : SqTgPlan}

noncomputable def SqTgDMap (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (v : Fin r → E) : (Fin r → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun z i := ∑ j, SqTgResid A u n v j i * z j
  map_add' x y := by ext i; simp [mul_add, sum_add_distrib]
  map_smul' t x := by ext i; simp [mul_left_comm, mul_sum]

lemma SqTgDMap_apply (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (v : Fin r → E) (z : Fin r → ℝ) (i : S) :
    SqTgDMap A u S n v z i = ∑ j, SqTgResid A u n v j i * z j := rfl

theorem SqTgDMap_mesh (h : SqTgResidual A u S n v D)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (he : (r:ℝ)*Real.sqrt D*δ ≤ ε) :
    SqRdMeshBound (SqTgDMap A u S n v) δ ε := by
  apply SqRdMeshBound.of_rows (D := SqTgDMap A u S n v) (fun (i : S) j => SqTgResid A u n v j i) (fun _ _ => rfl)
  intro i
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hδ) he
  have hh (j : Fin r) : |SqTgResid A u n v j i| ≤ Real.sqrt D := by
    have hh := (SqTgEnergy_sq i.property _).trans (h j)
    exact (Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans hh)).mpr (by rwa [sq_abs])
  simpa using sum_le_sum (s := univ) (fun j _ => hh j)

theorem SqTgDMap_shear (A : E →ₗ[ℝ] (Γ →+ ℝ)) (u : ι → Γ) (S : Finset ι)
    (n : Fin r → ι → ℤ) (v : Fin r → E) :
    SqRdShear (SqTgSpace A u S) (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S)
      (SqTgDMap A u S n v) := by
  let tags (i : S) (j : Fin r) := n j i
  apply SqRdShear.of_tags tags
  · intro y hy
    obtain ⟨x,hx⟩ := SqTgSpace_iff.mp hy
    exact SqTgSpace_tags.mpr ⟨x,0,fun i => by simp [hx i, SqTgForm]⟩
  · intro z
    apply SqTgSpace_tags.mpr
    refine ⟨0,z,fun i => ?_⟩
    change (∑ j, (n j i:ℝ)*z j) = _
    simp [SqTgForm, mul_comm]
  · intro z
    refine SqTgSpace_iff.mpr ⟨∑ j, z j • v j,fun i => ?_⟩
    change (∑ j, (n j i:ℝ)*z j) - SqTgDMap A u S n v z i = _
    rw [SqTgDMap_apply, SqTgSum_eval, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold SqTgResid
    ring
  · intro y hy
    obtain ⟨x,z,hz⟩ := SqTgSpace_tags.mp hy
    refine ⟨z,SqTgSpace_iff.mpr ⟨x,fun i => ?_⟩⟩
    change y i - (∑ j, (n j i:ℝ)*z j) = _
    rw [hz i]
    simp [SqTgForm, mul_comm]

theorem SqTgChosen_rdLow (h : SqTgValid b p) (hi : SqTgInputs b A u R)
    (q : SqTgChosen b p A u R S n v)
    (hsmall : (p.radius r:ℝ)*p.score r ≤ 1/200)
    (hhigh : SqTgLocalBound b p r ≤ (1/200)*b.cutoff)
    (htol : b.tolerance = 4*L) (hc : 0 < b.cutoff) (hΛ : 0 < Λ)
    {w : ℝ} (hu : 0 < w)
    (hcut : 5*L ≤ (p.radius r:ℝ)*(w/Λ)^2) (hpoint : p.score r*(5*L) ≤ (1/12:ℝ)^2)
    (hs : (r:ℝ)*p.residual r * (5*L) ≤ b.cutoff*(1/24:ℝ)^2)
    {main off : E → S → ℝ}
    (hb : SqTgOffset A u S main off b.cutoff L)
    (hP : SqTgCross main off (fun x => ‖x‖^2) b.cutoff Λ L a)
    {U : ℕ} (hU : 20*L ≤ (U:ℝ)^2) :
    SqRdLow (SqTgSpace (SqTgAdj A v) (SqTgRows u n) S) Λ w L a U := by
  obtain ⟨hr,hd,hsp⟩ := SqTgChosen_round h hi q hsmall hhigh
  rw [htol] at hr
  have he : (r:ℝ)*p.residual r ≤ b.cutoff/50 := by
    unfold SqTgLocalBound at hhigh
    linarith [h.base]
  exact SqRd_low_of_tag hΛ hu (h.score r q.few).le hcut hpoint hr hd hsp
    (SqTgOffset_tags q.residual hc (h.residual r q.few.le) hs he hb)
    (SqTgCross_tags r hc.le hΛ.le hP) hU

end



section
open Finset
variable {ι κ I Γ : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s L c H δ : ℝ} {b : ι → ℝ} {v : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)} {S : Finset I}
    {w : I → ι → ℤ} {z : I → ℤ}

noncomputable def SqTgMain (R : κ → ι → ℤ) (s : ℝ) (w : I → ι → ℤ)
    (S : Finset I) (x : SqAnSpace R) (i : S) : ℝ :=
  s * SqAnDot (w i) (fun j => x.fst.val j)

noncomputable def SqTgOff (R : κ → ι → ℤ) (L : ℝ) (z : I → ℤ)
    (S : Finset I) (x : SqAnSpace R) (i : S) : ℝ :=
  (z i : ℝ)/L * x.snd 0 + x.snd 1

lemma SqTgSpace_bounds (x : SqAnSpace R) :
    (∑ i, (x.fst.val i)^2) ≤ ‖x‖^2 ∧ |x.snd 0| ≤ ‖x‖ ∧ |x.snd 1| ≤ ‖x‖ := by
  have hn := SqAnSpace_norm x
  have hp : (0:ℝ) ≤ ∑ i, (x.fst.val i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith [sq_nonneg (x.snd 0), sq_nonneg (x.snd 1)], ?_, ?_⟩
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    linarith [sq_nonneg (x.snd 1)]
  · rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
    linarith [sq_nonneg (x.snd 0)]

lemma SqTgModel_error (h : SqAnModel R b v e g A s L) (S : Finset I)
    (w : I → ι → ℤ) (z : I → ℤ) (x : SqAnSpace R) (i : S) :
    SqTgMain R s w S x i + SqTgOff R L z S x i - A x (SqAnRows v e g w z i) =
      -(x.snd 0) * (SqAnDot (w i) b / L) := by
  rw [SqAnModel_row h, SqTgMain, SqTgOff, add_div]
  ring

theorem SqTgModel_offset (h : SqAnModel R b v e g A s L)
    (hc : 0 < c) (hs : 16*(5*H) ≤ c*(1/24:ℝ)^2)
    (hz : ∀ i ∈ S, |((z i:ℝ)+SqAnDot (w i) b)/L| ≤ 3)
    (herr : SqTgEnergy S (fun i => SqAnDot (w i) b / L) ≤ c/50) :
    SqTgOffset A (SqAnRows v e g w z) S (SqTgMain R s w S) (SqTgOff R L z S) c H := by
  intro x hx
  obtain ⟨_,h0,h1⟩ := SqTgSpace_bounds x
  constructor
  · intro i
    rw [SqAnModel_row h, SqTgMain, add_assoc, add_sub_cancel_left]
    have hb : 4*‖x‖ ≤ 1/24 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ) ≤ 1/24)]
      apply le_of_mul_le_mul_left _ hc
      linarith only [hx, hs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul (hz i i.property) h0 (abs_nonneg _) (by norm_num)]
  · simp_rw [SqTgModel_error h]
    rw [SqTgEnergy_scale, neg_sq, SqTgEnergy_attach S (fun i => SqAnDot (w i) b / L)]
    refine (mul_le_mul (by simpa using pow_le_pow_left₀ (abs_nonneg _) h0 2)
      herr (SqTgEnergy_nonneg _ _) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)

lemma SqTgModel_offset_bound
    (hd : ∀ i ∈ S, |SqAnDot (w i) b / L| ≤ δ)
    (hs : (S.card:ℝ)*δ^2 ≤ c/50) :
    SqTgEnergy S (fun i => SqAnDot (w i) b / L) ≤ c/50 := by
  refine le_trans ?_ hs
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hd i hi) 2

end




section
open Finset
variable {Γ E : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℕ} {A : E →ₗ[ℝ] (Γ →+ ℝ)} {v : Fin r → E} {D U : ℝ}

lemma SqTgCauchy_add {x y a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hx : x^2 ≤ a*b) (hy : y^2 ≤ c*d) :
    (x+y)^2 ≤ (a+c)*(b+d) := by
  have hh : (2*x*y)^2 ≤ (a*d+c*b)^2 := by
    linarith only [mul_le_mul hx hy (sq_nonneg _) (mul_nonneg ha hb),sq_nonneg (a*d-c*b)]
  have he := (le_abs_self _).trans ((sq_le_sq.mp hh).trans_eq
    (abs_of_nonneg (by positivity : 0 ≤ a*d+c*b)))
  linarith only [he,hx,hy]

noncomputable def SqTgTagSize (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (g : SqTgGroup Γ r) : ℝ := ∑ j, ((g.2 j:ℝ) - A (v j) g.1)^2

lemma SqTgAdj_square (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (g : SqTgGroup Γ r)
    (hU : 0 ≤ U) (h : ∀ x : E, (A x g.1)^2 ≤ U*‖x‖^2) (p : SqTgDual E r) :
    (SqTgAdj A v p g)^2 ≤ (U + SqTgTagSize A v g)*‖p‖^2 := by
  rw [SqTgAdj_apply,SqTgDual_norm,SqTgTagSize]
  exact SqTgCauchy_add hU (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (h p.fst)
    ((sum_mul_sq_le_sq_mul_sq univ (fun j => p.snd j)
      (fun j => (g.2 j:ℝ) - A (v j) g.1)).trans_eq (mul_comm _ _))

theorem SqTgAdj_primal (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (g : SqTgGroup Γ r)
    (hU : 0 ≤ U) (h : ∀ x : E, (A x g.1)^2 ≤ U*‖x‖^2)
    (hD : 0 ≤ D) (hs : U + SqTgTagSize A v g ≤ D^2) (p : SqTgDual E r) :
    |SqTgAdj A v p g| ≤ D*‖p‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow]
  exact (SqTgAdj_square A v g hU h p).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

noncomputable def SqTgRounded (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (g : Γ) : SqTgGroup Γ r := (g,fun j => round (A (v j) g))

lemma SqTgRounded_coord (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (g : Γ) (j : Fin r) :
    |((SqTgRounded A v g).2 j:ℝ) - A (v j) g| ≤ 1/2 := by
  rw [abs_sub_comm]
  exact abs_sub_round _

lemma SqTgTagSize_le {g : SqTgGroup Γ r}
    (h : ∀ j, |(g.2 j:ℝ) - A (v j) g.1| ≤ U) :
    SqTgTagSize A v g ≤ r*U^2 := by
  have hh := sum_le_sum (s := univ) (fun j _ =>
    pow_le_pow_left₀ (abs_nonneg _) (h j) 2)
  simpa only [SqTgTagSize,sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

lemma SqTgRounded_size (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E) (g : Γ) :
    SqTgTagSize A v (SqTgRounded A v g) ≤ (r:ℝ)/4 :=
  (SqTgTagSize_le (SqTgRounded_coord A v g)).trans_eq (by ring)

variable {ι κ : Type*} [Fintype ι] {R : κ → ι → ℤ} {s L : ℝ}
    {b : ι → ℝ} {a : ι → Γ} {e g : Γ}
    {Y : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}

noncomputable def SqTgBaseSize (s L : ℝ) (b : ι → ℝ) (w : ι → ℤ) (z k : ℤ) : ℝ :=
  s^2*(∑ i, (w i:ℝ)^2) + (((z:ℝ)+SqAnDot w b)/L)^2 + (k:ℝ)^2

lemma SqTgBaseSize_nonneg (s L : ℝ) (b : ι → ℝ) (w : ι → ℤ) (z k : ℤ) :
    0 ≤ SqTgBaseSize s L b w z k := by
  unfold SqTgBaseSize
  positivity

theorem SqTgModel_square (h : SqAnModel R b a e g Y s L)
    (w : ι → ℤ) (z k : ℤ) (x : SqAnSpace R) :
    (Y x (SqAnForm a e g w z k))^2 ≤ SqTgBaseSize s L b w z k*‖x‖^2 := by
  have h1 : (s*SqAnDot w (fun i => x.fst.val i))^2 ≤
      s^2*(∑ i, (w i:ℝ)^2)*(∑ i, (x.fst.val i)^2) := by
    rw [SqAnDot_apply,mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ
      (fun i => (w i:ℝ)) (fun i => x.fst.val i)) (sq_nonneg _)
  rw [h,SqAnBaseMap_eval,SqTgBaseSize,SqAnSpace_norm]
  exact SqTgCauchy_add (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _)
    (SqTgCauchy_add (by positivity) (by positivity) (sq_nonneg _) (sq_nonneg _)
      h1 (mul_pow _ _ _).le) (mul_pow _ _ _).le

theorem SqTgModel_primal (h : SqAnModel R b a e g Y s L)
    (v : Fin r → SqAnSpace R) (w : ι → ℤ) (z k : ℤ) (n : Fin r → ℤ)
    (hD : 0 ≤ D)
    (hcost : SqTgBaseSize s L b w z k +
      SqTgTagSize Y v (SqAnForm a e g w z k,n) ≤ D^2) (p : SqTgDual (SqAnSpace R) r) :
    |SqTgAdj Y v p (SqAnForm a e g w z k,n)| ≤ D*‖p‖ :=
  SqTgAdj_primal Y v _ (SqTgBaseSize_nonneg _ _ _ _ _ _)
    (SqTgModel_square h w z k) hD hcost p

end





section
open Finset
open scoped Classical Pointwise

variable {Γ E J : Type*} [AddCommGroup Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {A : E →ₗ[ℝ] (Γ →+ ℝ)} {r P H : ℕ} {v : Fin r → E} {κ : J → Γ}

noncomputable def SqTrBall (J : Type*) [Fintype J] (P : ℕ) :=
  (SqTrBox J P).filter fun n => SqTrIntSq n ≤ (P:ℝ)^2

lemma SqTrBall_mem {n : J → ℤ} : n ∈ SqTrBall J P ↔ SqTrIntSq n ≤ (P:ℝ)^2 := by
  rw [SqTrBall, mem_filter]
  exact ⟨And.right, fun h => ⟨SqTrBox_mem.mpr (SqTrIntSq_coord h), h⟩⟩

noncomputable def SqTrSeeds (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (κ : J → Γ) (P H : ℕ) : Finset (SqTgGroup Γ r) :=
  ((SqTrBall J P).image fun n => SqTgRounded A v (∑ i, n i • κ i)) ∪
  (((univ : Finset (Fin r)) ×ˢ range (H+1)).image fun p =>
    ((0:Γ), p.2 • SqTrUnit p.1))

lemma SqTrSeeds_mem {y : SqTgGroup Γ r} :
    y ∈ SqTrSeeds A v κ P H ↔
      (∃ n : J → ℤ, SqTrIntSq n ≤ (P:ℝ)^2 ∧ SqTgRounded A v (∑ i, n i • κ i) = y) ∨
      ∃ (j : Fin r) (m : ℕ), m ≤ H ∧ ((0:Γ), m • SqTrUnit j) = y := by
  simp only [SqTrSeeds, mem_union, mem_image, SqTrBall_mem, Prod.exists, mem_product,
    mem_univ, true_and, mem_range, Nat.lt_succ_iff]

lemma SqTrSeeds_zero (A : E →ₗ[ℝ] (Γ →+ ℝ)) (v : Fin r → E)
    (κ : J → Γ) (P H : ℕ) : 0 ∈ SqTrSeeds A v κ P H := by
  refine SqTrSeeds_mem.mpr (.inl ⟨0, ?_, ?_⟩)
  · simp [SqTrIntSq]
  · ext <;> simp [SqTgRounded]

def SqTrForget (r : ℕ) (f : Γ →+ ℤ) : SqTgGroup Γ r →+ ℤ :=
  f.comp (AddMonoidHom.fst Γ (Fin r → ℤ))

lemma SqTrForget_apply (f : Γ →+ ℤ) (x : SqTgGroup Γ r) : SqTrForget r f x = f x.1 := rfl

lemma SqTrSeeds_zero_value {f : Γ →+ ℤ} (hf : ∀ i, f (κ i) = 0)
    {y : SqTgGroup Γ r} (hy : y ∈ SqTrSeeds A v κ P H) : SqTrForget r f y = 0 := by
  rcases SqTrSeeds_mem.mp hy with ⟨n, _, rfl⟩ | ⟨j, m, _, rfl⟩
  · simp [SqTrForget_apply, SqTgRounded, map_sum, hf]
  · exact map_zero f


def SqTrShort (A : E →ₗ[ℝ] (Γ →+ ℝ)) (D : ℝ) (y : Γ) : Prop :=
  ∀ p : E, |A p y| ≤ D * ‖p‖

lemma SqTrShort.mono {x : Γ} {d D : ℝ} (h : SqTrShort A d x) (hd : d ≤ D) :
    SqTrShort A D x :=
  fun p => (h p).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

lemma SqTrShort.sub {x y : Γ} {d e : ℝ} (hx : SqTrShort A d x) (hy : SqTrShort A e y) :
    SqTrShort A (d+e) (x-y) := by
  intro p
  rw [map_sub, add_mul]
  exact (abs_sub _ _).trans (add_le_add (hx p) (hy p))

lemma SqTrShort.zsmul {x : Γ} {d : ℝ} (hx : SqTrShort A d x) (m : ℤ) :
    SqTrShort A (|(m:ℝ)| * d) (m • x) := by
  intro p
  rw [map_zsmul, zsmul_eq_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx p) (abs_nonneg _)

lemma SqTrShort.sums {K : Finset Γ} {d : ℝ} (h : ∀ y ∈ K, SqTrShort A d y)
    {N : ℕ} {z : Γ} (hz : z ∈ N • K) : SqTrShort A (N*d) z := by
  obtain ⟨f, hf, rfl⟩ := SqTr_sumset.mp hz
  intro p
  rw [map_sum, mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h _ (hf i) p)

lemma SqTrShort.differences {K : Finset Γ} {d : ℝ} (h : ∀ y ∈ K, SqTrShort A d y)
    {N : ℕ} {z : Γ} (hz : z ∈ (N • K) - (N • K)) : SqTrShort A (2*N*d) z := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hz
  rw [mul_assoc, two_mul]
  exact (SqTrShort.sums h hx).sub (SqTrShort.sums h hy)

lemma SqTrKernel_sq {U : ℝ} (hκ : ∀ p : E, ∑ j, (A p (κ j))^2 ≤ U^2 * ‖p‖^2)
    {n : J → ℤ} (hn : SqTrIntSq n ≤ (P:ℝ)^2) (p : E) :
    (A p (∑ i, n i • κ i))^2 ≤ (P:ℝ)^2 * U^2 * ‖p‖^2 := by
  rw [map_sum, mul_assoc]
  simp only [map_zsmul, zsmul_eq_mul]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun j => (n j:ℝ)) (fun j => A p (κ j))).trans
    (mul_le_mul hn (hκ p) (by positivity) (sq_nonneg _))

theorem SqTrSeeds_short {U D : ℝ} (hκ : ∀ p : E, ∑ j, (A p (κ j))^2 ≤ U^2 * ‖p‖^2)
    (hD : 0 ≤ D) (h1 : (P:ℝ)^2 * U^2 + (r:ℝ)/4 ≤ D^2)
    (h2 : (r:ℝ)*(H:ℝ)^2 ≤ D^2)
    {y : SqTgGroup Γ r} (hy : y ∈ SqTrSeeds A v κ P H) : SqTrShort (SqTgAdj A v) D y := by
  rcases SqTrSeeds_mem.mp hy with ⟨n, hn, rfl⟩ | ⟨j, m, hm, rfl⟩
  · exact SqTgAdj_primal A v _ (by positivity) (SqTrKernel_sq hκ hn) hD
      ((add_le_add le_rfl (SqTgRounded_size A v _)).trans h1)
  · refine SqTgAdj_primal A v _ (le_refl 0) (fun x => ?_) hD ?_
    · simp
    rw [zero_add]
    refine le_trans (SqTgTagSize_le (U := (H:ℝ)) ?_) h2
    intro i
    simp only [map_zero, sub_zero]
    exact_mod_cast SqTrBox_mem.mp (SqTrUnit_box j hm) i

end





section
open Finset

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E →ₗ[ℝ] (ι → ℝ)} {R M B ρ : ℝ} {n : ℕ}

noncomputable def SqCvSize (F : E →ₗ[ℝ] (ι → ℝ)) (R : ℝ) (p : E) : ℝ :=
  R * ∑ i, |F p i|

theorem SqCvSize.nonneg (F : E →ₗ[ℝ] (ι → ℝ)) (hR : 0 ≤ R) (p : E) :
    0 ≤ SqCvSize F R p := by
  unfold SqCvSize
  positivity

theorem SqCvSize.smul (F : E →ₗ[ℝ] (ι → ℝ)) (R c : ℝ) (p : E) :
    SqCvSize F R (c • p) = |c| * SqCvSize F R p := by
  simp only [SqCvSize, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]
  ring

theorem SqCvSize.sub (F : E →ₗ[ℝ] (ι → ℝ)) (hR : 0 ≤ R) (p q : E) :
    SqCvSize F R (p-q) ≤ SqCvSize F R p + SqCvSize F R q := by
  rw [SqCvSize, SqCvSize, SqCvSize, ← mul_add, ← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ hR
  apply sum_le_sum
  intro i _
  rw [map_sub, Pi.sub_apply]
  exact abs_sub _ _

theorem SqCvSize.residual (hR : 0 ≤ R) {p q : E} (hp : SqCvSize F R p ≤ M)
    (hq : SqCvSize F R q ≤ M) {c : ℝ} (hc : |c| ≤ 1) :
    SqCvSize F R (p-c • q) ≤ 2*M := by
  apply (SqCvSize.sub F hR p _).trans
  rw [SqCvSize.smul]
  linarith only [hp,hq,mul_le_of_le_one_left (SqCvSize.nonneg F hR q) hc]

def SqCvNet (U : Set E) (ρ B : ℝ) (v : Fin n → E) : Prop :=
  (∀ j, v j ∈ U) ∧ ∀ p ∈ U, ∃ d : Fin n → ℝ,
    (∑ j, |d j|) ≤ B ∧ ‖p - ∑ j, d j • v j‖ ≤ ρ

theorem SqCv_net_single {U : Set E} (h : ∀ p ∈ U, ‖p‖ ≤ ρ) (hB : 0 ≤ B) :
    SqCvNet U ρ B (fun _ : Fin 0 => (0:E)) := by
  refine ⟨fun i => Fin.elim0 i, fun p hp => ⟨0, ?_, ?_⟩⟩
  · simpa using hB
  · simpa using h p hp



theorem SqCvNet.lift {U : Set E} {q : E} (hq : q ∈ U) (c : E → ℝ)
    (hc : ∀ p ∈ U, |c p| ≤ 1) {u : Fin n → E}
    (hu : SqCvNet ((fun p => p - c p • q) '' U) ρ B u) :
    ∃ v : Fin (n+1) → E, SqCvNet U ρ (1+2*B) v := by
  choose v hv he using hu.1
  refine ⟨Fin.cons q v, ?_, fun p hp => ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact hq
    | succ j => simpa using hv j
  obtain ⟨d,hd,hr⟩ := hu.2 _ ⟨p,hp,rfl⟩
  let t := ∑ j, d j * c (v j)
  have ht : |t| ≤ B := by
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ hd)
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc _ (hv i))
  refine ⟨Fin.cons (c p - t) d, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    linarith only [hd, ht, abs_sub (c p) t, hc p hp]
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have heq : ∑ j, d j • u j = (∑ j, d j • v j) - t • q := by
      simp only [← he, smul_sub, smul_smul, sum_sub_distrib, t, sum_smul]
    rw [heq] at hr
    rw [show p - ((c p - t) • q + ∑ j, d j • v j) =
          p - c p • q - ((∑ j, d j • v j) - t • q) by rw [sub_smul]; abel]
    exact hr

end





section
open Finset
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E →ₗ[ℝ] (ι → ℝ)} {R M ρ : ℝ} {U : Set E} {W : Submodule ℝ E}

def SqCvFrame (F : E →ₗ[ℝ] (ι → ℝ)) (R ρ M : ℝ) (W : Submodule ℝ E) (n : ℕ) : Prop :=
  ∃ u : Fin n → E, Orthonormal ℝ u ∧ (∀ i, u i ∈ W) ∧
    ∀ i, ρ * SqCvSize F R (u i) ≤ M

theorem SqCv_axis (hR : 0 ≤ R) (hρ : 0 ≤ ρ) {p : E} (hp : p ∈ W)
    (ht : ρ < ‖p‖) (hs : SqCvSize F R p ≤ M) :
    ∃ a : E, ‖a‖ = 1 ∧ a ∈ W ∧ ‖p‖ • a = p ∧ ρ * SqCvSize F R a ≤ M := by
  have hn := hρ.trans_lt ht
  let a := ‖p‖⁻¹ • p
  have he : ‖p‖ • a = p := smul_inv_smul₀ hn.ne' _
  refine ⟨a, ?_, W.smul_mem _ hp, he, ?_⟩
  · rw [show a = ‖p‖⁻¹ • p by rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  · apply (mul_le_mul_of_nonneg_right ht.le (SqCvSize.nonneg F hR a)).trans
    have hh := SqCvSize.smul F R ‖p‖ a
    rw [he, abs_of_nonneg hn.le] at hh
    exact hh.symm.trans_le hs

theorem SqCvFrame.extend {n : ℕ} {a : E} (ha : ‖a‖ = 1) (hw : a ∈ W)
    (hs : ρ * SqCvSize F R a ≤ M)
    (h : SqCvFrame F R ρ M (W ⊓ (ℝ ∙ a)ᗮ) n) :
    SqCvFrame F R ρ M W (n+1) := by
  obtain ⟨u,hu,huW,hb⟩ := h
  have ho (j : Fin n) : ⟪a,u j⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (huW j).2
  refine ⟨Fin.cons a u, ?_, ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · simp [ha]
    · simp [ho]
      exact Ne.symm (Fin.succ_ne_zero _)
    · simp
      exact inner_eq_zero_symm.mpr (ho _)
    · simp [orthonormal_iff_ite.mp hu]
  · intro j
    cases j using Fin.cases with
    | zero => exact hw
    | succ i => simpa using (huW i).1
  · intro j
    cases j using Fin.cases with
    | zero => exact hs
    | succ i => simpa using hb i



theorem SqCv_compress (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (k : ℕ)
    (hM : 0 ≤ M) (hU : IsCompact U) (hW : U ⊆ W)
    (hb : ∀ p ∈ U, SqCvSize F R p ≤ M) :
    (∃ n ≤ k, ∃ v : Fin n → E, SqCvNet U ρ (2^k-1) v) ∨
      SqCvFrame F R ρ (2^k*M) W (k+1) := by
  induction k generalizing U W M with
  | zero =>
    by_cases h : ∀ p ∈ U, ‖p‖ ≤ ρ
    · exact Or.inl ⟨0,le_rfl,_,SqCv_net_single h (by norm_num)⟩
    push Not at h
    obtain ⟨p,hp,ht⟩ := h
    obtain ⟨a,ha,hw,_,hs⟩ := SqCv_axis hR hρ (hW hp) ht (hb _ hp)
    refine Or.inr ⟨fun _ => a, ?_, fun _ => hw, fun _ => by simpa using hs⟩
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := by omega
    simp [hij,ha]
  | succ k ih =>
    by_cases h : ∀ p ∈ U, ‖p‖ ≤ ρ
    · exact Or.inl ⟨0,Nat.zero_le _,_,SqCv_net_single h
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))⟩
    push Not at h
    obtain ⟨p,hp,ht⟩ := h
    obtain ⟨q,hq,hmax⟩ := hU.exists_isMaxOn ⟨p,hp⟩ continuous_norm.continuousOn
    have ht' : ρ < ‖q‖ := ht.trans_le (hmax hp)
    have hq' := hρ.trans_lt ht'
    obtain ⟨a,ha,hw,he,hs⟩ := SqCv_axis hR hρ (hW hq) ht' (hb _ hq)
    let c (z : E) := ⟪a,z⟫ / ‖q‖
    have hc (z : E) (hz : z ∈ U) : |c z| ≤ 1 := by
      unfold c
      rw [abs_div, abs_of_pos hq', div_le_iff₀ hq', one_mul]
      exact (abs_real_inner_le_norm _ _).trans (by rw [ha,one_mul]; exact hmax hz)
    let P (z : E) := z - c z • q
    have hPc : Continuous P := by unfold P c; fun_prop
    have hPW : P '' U ⊆ (↑(W ⊓ (ℝ ∙ a)ᗮ : Submodule ℝ E) : Set E) := by
      rintro _ ⟨z,hz,rfl⟩
      refine ⟨W.sub_mem (hW hz) (W.smul_mem _ (hW hq)), ?_⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have heq : c z • q = ⟪a,z⟫ • a := by
        calc
          _ = c z • ‖q‖ • a := by rw [he]
          _ = _ := by rw [smul_smul, show c z * ‖q‖ = ⟪a,z⟫ from div_mul_cancel₀ _ hq'.ne']
      simp only [P,heq,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,ha,one_pow,mul_one,sub_self]
    have hPb : ∀ z ∈ P '' U, SqCvSize F R z ≤ 2*M := by
      rintro _ ⟨z,hz,rfl⟩
      exact SqCvSize.residual hR (hb _ hz) (hb _ hq) (hc z hz)
    rcases ih (by positivity) (hU.image hPc) hPW hPb with ⟨n,hn,u,hu⟩ | hf
    · obtain ⟨v,hv⟩ := SqCvNet.lift hq c hc hu
      refine Or.inl ⟨n+1, Nat.succ_le_succ hn, v, ?_⟩
      rwa [show (2:ℝ)^(k+1)-1 = 1 + 2*(2^k-1) by ring]
    · right
      rw [show (2:ℝ)^k * (2*M) = 2^(k+1)*M by ring] at hf
      exact SqCvFrame.extend ha hw (hs.trans (le_mul_of_one_le_left hM
        (one_le_pow₀ (by norm_num)))) hf

end




section
open Finset
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : E →ₗ[ℝ] (ι → ℝ)} {R ρ : ℝ}



def SqCvFamily (F : E →ₗ[ℝ] (ι → ℝ)) (R : ℝ) : Set E :=
  {p | p ∈ (LinearMap.ker F)ᗮ ∧ SqCvSize F R p ≤ 1}

variable [FiniteDimensional ℝ E]

theorem SqCvFamily.rep {p : E} (hp : SqCvSize F R p ≤ 1) :
    ∃ q ∈ SqCvFamily F R, F q = F p := by
  let K := LinearMap.ker F
  have he : F (p - K.starProjection p) = F p := by
    rw [map_sub, LinearMap.mem_ker.mp (K.starProjection_apply_mem p), sub_zero]
  refine ⟨_,⟨K.sub_starProjection_mem_orthogonal p, ?_⟩,he⟩
  simpa only [SqCvSize,he] using hp

theorem SqCvFamily.compact (F : E →ₗ[ℝ] (ι → ℝ)) (hR : 0 < R) :
    IsCompact (SqCvFamily F R) := by
  let W := (LinearMap.ker F)ᗮ
  obtain ⟨g,hg⟩ := (F.domRestrict W).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_domRestrict_iff.mpr
      (LinearMap.ker F).orthogonal_disjoint.symm))
  let G := g.toContinuousLinearMap
  have hc : Continuous (SqCvSize F R) := by
    have := F.continuous_of_finiteDimensional
    unfold SqCvSize
    fun_prop
  have hclosed : IsClosed (SqCvFamily F R) :=
    (LinearMap.ker F).isClosed_orthogonal.inter (isClosed_le hc continuous_const)
  apply (isCompact_closedBall (0:E) (‖G‖ * (1/R))).of_isClosed_subset hclosed
  rintro p ⟨hp,hs⟩
  have he : G (F p) = (⟨p,hp⟩ : W) := LinearMap.congr_fun hg ⟨p,hp⟩
  have hf : ‖F p‖ ≤ 1/R := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine le_trans (single_le_sum (f := fun j => |F p j|)
      (fun j _ => abs_nonneg _) (mem_univ i)) ?_
    exact (le_div_iff₀' hR).mpr hs
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖(⟨p,hp⟩ : W)‖ ≤ _
  rw [← he]
  exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))



theorem SqCvFamily.compress (F : E →ₗ[ℝ] (ι → ℝ)) (hR : 0 < R) (hρ : 0 ≤ ρ) (k : ℕ) :
    (∃ n ≤ k, ∃ v : Fin n → E, SqCvNet (SqCvFamily F R) ρ (2^k-1) v) ∨
      SqCvFrame F R ρ (2^k) (LinearMap.ker F)ᗮ (k+1) := by
  simpa only [mul_one] using SqCv_compress (F := F) hR.le hρ k zero_le_one
    (SqCvFamily.compact F hR) (W := (LinearMap.ker F)ᗮ) (fun _ hp => hp.1)
    (fun _ hp => hp.2)

end





section
open Finset

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
  {r : ι → ℝ} {F : E →ₗ[ℝ] (ι → ℝ)} {L : E →ₗ[ℝ] ℝ}

theorem SqCv_weights (hr : ∀ i, 0 ≤ r i)
    (h : ∀ p : E, L p ≤ ∑ i, r i * |F p i|) :
    ∃ x : ι → ℝ, (∀ p : E, ∑ i, x i * F p i = L p) ∧ ∀ i, |x i| ≤ r i := by
  classical
  let N := fun y : ι → ℝ => ∑ i, r i * |y i|
  have hscale (c : ℝ) (hc : 0 < c) (y : ι → ℝ) : N (c • y) = c * N y := by
    simp only [N, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hadd (y z : ι → ℝ) : N (y + z) ≤ N y + N z := by
    unfold N
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (hr i)
  obtain ⟨g,hg⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have he (y : LinearMap.range F) : F (g y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hg y)
  have heq {p q : E} (hp : F p = F q) : L p = L q := by
    have hu := h (p-q)
    have hl := h (q-p)
    simp only [map_sub, hp, sub_self, Pi.zero_apply, abs_zero, mul_zero,
      sum_const_zero] at hu hl
    exact le_antisymm (sub_nonpos.mp hu) (sub_nonpos.mp hl)
  let f : (ι → ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range F, L.comp g⟩
  have hdom (y : f.domain) : f y ≤ N y := by
    have ht : L (g y) ≤ N (F (g y)) := h _
    rw [he] at ht
    exact ht
  obtain ⟨G,hG,hbound⟩ := exists_extension_of_le_sublinear f N hscale hadd hdom
  let x (i : ι) := G (Pi.single i 1)
  have hsum (y : ι → ℝ) : ∑ i, x i * y i = G y := by
    conv_rhs => rw [pi_eq_sum_univ' y, map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨x, fun p => ?_, fun i => ?_⟩
  · rw [hsum]
    exact (hG (F.rangeRestrict p)).trans (heq (he _))
  · have hu := hbound (Pi.single i 1)
    have hl := hbound (-Pi.single i 1)
    have hs : N (Pi.single i 1) = r i := by
      unfold N
      rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hj])]
      simp
    have hn (y : ι → ℝ) : N (-y) = N y := by simp [N]
    rw [hs] at hu
    rw [map_neg, hn, hs] at hl
    exact abs_le.mpr ⟨neg_le.mp hl, hu⟩

theorem SqCv_box_polar (hr : ∀ i, 0 ≤ r i) :
    (∃ x : ι → ℝ, (∀ p : E, ∑ i, x i * F p i = L p) ∧ ∀ i, |x i| ≤ r i) ↔
      ∀ p : E, L p ≤ ∑ i, r i * |F p i| := by
  refine ⟨?_, SqCv_weights hr⟩
  rintro ⟨x,hx,hb⟩ p
  rw [← hx]
  apply sum_le_sum
  intro i _
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hb i) (abs_nonneg _)

theorem SqCv_weights_const {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ p : E, L p ≤ R * ∑ i, |F p i|) :
    ∃ x : ι → ℝ, (∀ p : E, ∑ i, x i * F p i = L p) ∧ ∀ i, |x i| ≤ R := by
  exact SqCv_weights (F := F) (L := L) (r := fun _ => R) (fun _ => hR)
    (fun p => by simpa only [mul_sum] using h p)

end





section
open Finset

variable {ι E Γ : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
  {F : E →ₗ[ℝ] (ι → ℝ)} {r : ι → ℝ} {a R : ℝ}

theorem SqCv_grade_weights (hr : ∀ i, 0 ≤ r i) (ha : 0 ≤ a)
    (h : ∀ p : E, a ≤ ∑ i, r i * |1 - F p i|) :
    ∃ x : ι → ℝ, (∀ i, |x i| ≤ r i) ∧ ∑ i, x i = a ∧
      ∀ p : E, ∑ i, x i * F p i = 0 := by
  let G : (ℝ × E) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun y i => y.1 - F y.2 i
      map_add' := by intro x y; ext i; simp; ring
      map_smul' := by intro t x; ext i; simp [mul_sub] }
  let L : (ℝ × E) →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ E
  have hb (y : ℝ × E) : L y ≤ ∑ i, r i * |G y i| := by
    obtain ⟨t,p⟩ := y
    change a * t ≤ ∑ i, r i * |t - F p i|
    rcases le_or_gt t 0 with ht | ht
    · exact (mul_nonpos_of_nonneg_of_nonpos ha ht).trans
        (sum_nonneg fun i _ => mul_nonneg (hr i) (abs_nonneg _))
    apply le_trans (mul_le_mul_of_nonneg_right (h (t⁻¹ • p)) ht.le)
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    have he : t - F p i = t * (1 - F (t⁻¹ • p) i) := by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_sub, mul_one, mul_inv_cancel_left₀ ht.ne']
    rw [he, abs_mul, abs_of_pos ht]
    exact le_of_eq (by ring)
  obtain ⟨x,hx,hb'⟩ := SqCv_weights hr hb
  refine ⟨x,hb',?_,fun p => ?_⟩
  · simpa [G, L] using hx (1,0)
  · simpa [G, L] using hx (0,p)

theorem SqCv_grade_subset (I : Finset ι) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (h : ∀ p : E, a ≤ R * ∑ i ∈ I, |1 - F p i|) :
    ∃ x : ι → ℝ, (∀ i ∉ I, x i = 0) ∧ (∀ i, |x i| ≤ R) ∧ ∑ i, x i = a ∧
      ∀ p : E, ∑ i, x i * F p i = 0 := by
  classical
  let r (i : ι) := if i ∈ I then R else 0
  have hr (i : ι) : 0 ≤ r i := by unfold r; split <;> simp [hR]
  have hw (p : E) : a ≤ ∑ i, r i * |1 - F p i| := by
    simpa only [r, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter, mul_sum] using h p
  obtain ⟨x,hx,he,hf⟩ := SqCv_grade_weights hr ha hw
  refine ⟨x, fun i hi => ?_, fun i => (hx i).trans ?_, he, hf⟩
  · simpa [r, hi] using hx i
  · unfold r
    split <;> simp [hR]

variable [AddCommGroup Γ]

noncomputable def SqCvAllEval (w : ι → Γ) : (Γ →+ ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun p i := p (w i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem SqCv_grade_real (w : ι → Γ) (I : Finset ι) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (h : ∀ f : Γ →+ ℝ, a ≤ R * ∑ i ∈ I, |1 - f (w i)|) :
    ∃ x : ι → ℝ, (∀ i ∉ I, x i = 0) ∧ (∀ i, |x i| ≤ R) ∧ ∑ i, x i = a ∧
      ∀ f : Γ →+ ℝ, ∑ i, x i * f (w i) = 0 :=
  SqCv_grade_subset (F := SqCvAllEval w) I hR ha h

end





section
open Finset

variable {ι κ Γ : Type*} [AddCommGroup Γ]

noncomputable def SqCvGroupSpace (w : ι → Γ) : Submodule ℝ (ι → ℝ) := {
  carrier := {x | ∃ f : Γ →+ ℝ, ∀ i, x i = f (w i)}
  zero_mem' := ⟨0, fun _ => rfl⟩, add_mem' := by
    rintro x y ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f+g, fun i => by simp [hf i, hg i]⟩
  smul_mem' := by
    rintro t x ⟨f,hf⟩
    exact ⟨t • f, fun i => by simp [hf i]⟩ }

theorem SqCvGroupSpace_mem {w : ι → Γ} {x : ι → ℝ} :
    x ∈ SqCvGroupSpace w ↔ ∃ f : Γ →+ ℝ, ∀ i, x i = f (w i) := Iff.rfl

variable {L : Submodule ℤ Γ}

noncomputable def SqCvCoords (b : Module.Basis κ ℤ L) (w : ι → L) (i : ι) (j : κ) : ℤ :=
  b.repr (w i) j

theorem SqCvCoords_space [Fintype κ] (b : Module.Basis κ ℤ L) (w : ι → L) :
    SqCvSpace (SqCvCoords b w) = SqCvGroupSpace (fun i => (w i).val) := by
  ext x
  rw [SqCvGroupSpace_mem]
  constructor
  · rintro ⟨θ, rfl⟩
    obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℝ).extension_property
      L.subtype L.injective_subtype (b.constr ℤ θ)
    refine ⟨f.toAddMonoidHom, fun i => ?_⟩
    change (∑ j, (b.repr (w i) j : ℝ) * θ j) = (f.comp L.subtype) (w i)
    rw [hf, b.constr_apply_fintype ℤ]
    simp only [zsmul_eq_mul, b.equivFun_apply]
  · rintro ⟨f, hf⟩
    refine ⟨fun j => f (b j).val, funext fun i => ?_⟩
    change (∑ j, (b.repr (w i) j : ℝ) * f (b j).val) = x i
    rw [hf i]
    have he := congrArg (fun z : L => f z.val) (b.sum_repr (w i))
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum,
      map_zsmul, zsmul_eq_mul] using he

variable [Fintype ι]

theorem SqCvCoords_relations (b : Module.Basis κ ℤ L) (w : ι → L) (a : ι → ℤ) :
    (∀ j, ∑ i, a i * SqCvCoords b w i j = 0) ↔ ∑ i, a i • (w i).val = 0 := by
  let z := ∑ i, a i • w i
  have he (j : κ) : b.repr z j = ∑ i, a i * SqCvCoords b w i j := by
    simp [z, SqCvCoords, map_sum, Finsupp.finsetSum_apply]
  have hv : z.val = ∑ i, a i • (w i).val := by
    simp only [z, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  rw [← hv, show z.val = 0 ↔ z = 0 from ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩]
  constructor
  · intro hm
    apply b.repr.injective
    ext j
    rw [he, hm, map_zero]
    rfl
  · intro hz j
    rw [← he, hz, map_zero]
    rfl

theorem SqCv_lattice_rep (w : ι → Γ) (z : Γ) :
    z ∈ AddSubgroup.closure (Set.range w) ↔ ∃ a : ι → ℤ, ∑ i, a i • w i = z := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_span_range_iff_exists_fun]



theorem SqCv_coordinates_of_span (w : ι → Γ)
    [Module.IsTorsionFree ℤ (Submodule.span ℤ (Set.range w))] :
    ∃ (d : ℕ) (v : ι → Fin d → ℤ), SqCvSpace v = SqCvGroupSpace w ∧
      ∀ a : ι → ℤ, (∀ j, ∑ i, a i * v i j = 0) ↔ ∑ i, a i • w i = 0 := by
  let P := Submodule.span ℤ (Set.range w)
  let r (i : ι) : P := ⟨w i, Submodule.subset_span (Set.mem_range_self i)⟩
  have : Module.Finite ℤ P := Module.Finite.span_of_finite ℤ (Set.finite_range w)
  let b := Module.finBasis ℤ P
  exact ⟨_, SqCvCoords b r, SqCvCoords_space b r, SqCvCoords_relations b r⟩

theorem SqCv_coordinates [IsAddTorsionFree Γ] (w : ι → Γ) :
    ∃ (d : ℕ) (v : ι → Fin d → ℤ), SqCvSpace v = SqCvGroupSpace w ∧
      ∀ a : ι → ℤ, (∀ j, ∑ i, a i * v i j = 0) ↔ ∑ i, a i • w i = 0 :=
  by
    letI : HasUniqueDiv Γ := ⟨fun {_} hn {x y} =>
      eq_of_nsmul_eq_nsmul_of_addCommute hn (add_comm x y)⟩
    exact SqCv_coordinates_of_span w

end




section
open MeasureTheory Set
open scoped ENNReal

def SqCvNice {X : Type*} [TopologicalSpace X] (f : X → ℝ) : Prop :=
  Continuous f ∧ HasCompactSupport f ∧ ∀ x, 0 ≤ f x

def SqCvMidpoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ (f g k : X → ℝ), SqCvNice f → SqCvNice g → SqCvNice k →
    (∀ x y, f x * g y ≤ k ((1/2 : ℝ) • (x+y))^2) →
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ (∫ x, k x ∂μ)^2

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ}

theorem SqCvNice.integrable [MeasurableSpace X] [BorelSpace X]
    (hf : SqCvNice f) (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    Integrable f μ :=
  hf.1.integrable_of_hasCompactSupport hf.2.1

theorem SqCvNice.scale (hf : SqCvNice f) {c : ℝ} (hc : 0 ≤ c) :
    SqCvNice (fun x => c * f x) :=
  ⟨continuous_const.mul hf.1, hf.2.1.mul_left (f := fun _ => c),
    fun x => mul_nonneg hc (hf.2.2 x)⟩

theorem SqCvNice.levelCompact (hf : SqCvNice f) {t : ℝ} (ht : 0 < t) :
    IsCompact {x | t ≤ f x} :=
  IsCompact.of_isClosed_subset hf.2.1 (isClosed_le continuous_const hf.1)
    (fun x hx => subset_tsupport f (show f x ≠ 0 from (ht.trans_le hx).ne'))

theorem SqCvNice.maximum [Nonempty X] (hf : SqCvNice f) :
    ∃ a : X, ∀ x : X, f x ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ :=
    (hf.2.1.isCompact_range hf.1).exists_isMaxOn (range_nonempty f) continuous_id.continuousOn
  exact ⟨a, fun x => isMaxOn_iff.mp ha _ (mem_range_self x)⟩

theorem SqCv_mid_length {A B C : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty)
    (hmid : ∀ a ∈ A, ∀ b ∈ B, (a+b)/2 ∈ C) :
    volume A + volume B ≤ 2 * volume C := by
  obtain ⟨a, ha', ham⟩ := hA.exists_isMaxOn ha continuous_id.continuousOn
  obtain ⟨b, hb', hbm⟩ := hB.exists_isMinOn hb continuous_id.continuousOn
  let L : Set ℝ := (fun x => x + (-b)) ⁻¹' A
  let R : Set ℝ := (fun x => x + (-a)) ⁻¹' B
  have hdis : AEDisjoint volume L R := by
    refine measure_mono_null (t := {a+b}) ?_ (measure_singleton _)
    intro x hx
    have hl : x + (-b) ≤ a := isMaxOn_iff.mp ham _ hx.1
    have hr : b ≤ x + (-a) := isMinOn_iff.mp hbm _ hx.2
    exact mem_singleton_iff.mpr (by linarith)
  have hm : MeasurableSet R := hB.measurableSet.preimage (by fun_prop)
  have hs : L ∪ R ⊆ ((1/2 : ℝ) * ·) ⁻¹' C := by
    rintro x (hx | hx)
    · change 1/2*x ∈ C
      rw [show (1:ℝ)/2*x = (x + -b + b)/2 by ring]
      exact hmid _ hx _ hb'
    · change 1/2*x ∈ C
      rw [show (1:ℝ)/2*x = (a + (x + -a))/2 by ring]
      exact hmid _ ha' _ hx
  have h := measure_mono (μ := volume) hs
  rw [measure_union₀ hm.nullMeasurableSet hdis, Real.volume_preimage_mul_left (by norm_num)] at h
  norm_num [L, R] at h
  exact h

theorem SqCvNice.layer {f : ℝ → ℝ} (hf : SqCvNice f) :
    ENNReal.ofReal (∫ x, f x) = ∫⁻ t in Ioi 0, volume {x | t ≤ f x} := by
  have hnn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall hf.2.2
  rw [ofReal_integral_eq_lintegral_ofReal (hf.integrable volume) hnn,
    lintegral_eq_lintegral_meas_le volume hnn hf.1.aemeasurable]

theorem SqCv_level_measurable (f : ℝ → ℝ) :
    Measurable (fun t => volume {x | t ≤ f x}) := by
  apply Antitone.measurable
  intro t s h
  apply measure_mono
  exact fun _ hx => h.trans hx

theorem SqCv_mid_normalized {f g k : ℝ → ℝ} (hf : SqCvNice f) (hg : SqCvNice g)
    (hk : SqCvNice k) {a b : ℝ} (ha : ∀ x, f x ≤ f a) (hb : ∀ x, g x ≤ g b)
    (heq : f a = g b) (hmid : ∀ x y, f x * g y ≤ k ((x+y)/2)^2) :
    (∫ x, f x) + (∫ x, g x) ≤ 2 * (∫ x, k x) := by
  have hfi : 0 ≤ ∫ x, f x := integral_nonneg hf.2.2
  have hgi : 0 ≤ ∫ x, g x := integral_nonneg hg.2.2
  have hki : 0 ≤ ∫ x, k x := integral_nonneg hk.2.2
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add hfi hgi,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), hf.layer, hg.layer, hk.layer,
    ← lintegral_add_left (SqCv_level_measurable f), ← lintegral_const_mul _ (SqCv_level_measurable k)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  norm_num only [ENNReal.ofReal_ofNat]
  by_cases h : t ≤ f a
  · refine SqCv_mid_length (hf.levelCompact ht) (hg.levelCompact ht)
      ⟨a, h⟩ ⟨b, h.trans_eq heq⟩ (fun x hx y hy => ?_)
    change t ≤ f x at hx
    change t ≤ g y at hy
    change t ≤ k ((x+y)/2)
    have hsq := (mul_le_mul hx hy ht.le (hf.2.2 x)).trans (hmid x y)
    nlinarith [hk.2.2 ((x+y)/2)]
  · have h1 : {x | t ≤ f x} = ∅ := eq_empty_of_forall_notMem (fun x hx => h (le_trans hx (ha x)))
    have h2 : {x | t ≤ g x} = ∅ :=
      eq_empty_of_forall_notMem (fun x hx => h (le_trans hx ((hb x).trans_eq heq.symm)))
    simp [h1, h2]

theorem SqCv_mid_unnormalize {A B F G K : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hF : 0 ≤ F) (hG : 0 ≤ G)
    (h : B*F + A*G ≤ 2 * (Real.sqrt (A*B) * K)) :
    F*G ≤ K^2 := by
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_left _ (mul_pos hA hB)
  nlinarith [sq_nonneg (B*F-A*G)]

theorem SqCv_mid_line : SqCvMidpoint (volume : Measure ℝ) := by
  intro f g k hf hg hk hmid
  obtain ⟨a, ha⟩ := hf.maximum
  obtain ⟨b, hb⟩ := hg.maximum
  by_cases hfa : 0 < f a
  · by_cases hgb : 0 < g b
    · have h := SqCv_mid_normalized (hf.scale hgb.le) (hg.scale hfa.le)
        (hk.scale (Real.sqrt_nonneg (f a * g b)))
        (a := a) (b := b) (fun x => mul_le_mul_of_nonneg_left (ha x) hgb.le)
        (fun x => mul_le_mul_of_nonneg_left (hb x) hfa.le) (mul_comm _ _)
        (fun x y => by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hp := mul_le_mul_of_nonneg_left (hmid x y) (mul_pos hfa hgb).le
          rw [smul_eq_mul, one_div, inv_mul_eq_div] at hp
          linarith only [hp])
      rw [integral_const_mul, integral_const_mul, integral_const_mul] at h
      exact SqCv_mid_unnormalize hfa hgb (integral_nonneg hf.2.2) (integral_nonneg hg.2.2) h
    · have he : g = 0 := funext (fun x => le_antisymm ((hb x).trans (not_lt.mp hgb)) (hg.2.2 x))
      rw [he]
      simpa using sq_nonneg (∫ x, k x)
  · have he : f = 0 := funext (fun x => le_antisymm ((ha x).trans (not_lt.mp hfa)) (hf.2.2 x))
    rw [he]
    simpa using sq_nonneg (∫ x, k x)

end




section
open MeasureTheory MeasureTheory.Measure Set

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem SqCvNice.slice {f : X × Y → ℝ} (hf : SqCvNice f) (x : X) :
    SqCvNice (fun y => f (x,y)) := by
  refine ⟨hf.1.comp (continuous_const.prodMk continuous_id), ?_, fun y => hf.2.2 _⟩
  apply HasCompactSupport.intro ((show IsCompact (tsupport f) from hf.2.1).image continuous_snd)
  intro y hy
  exact image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(x,y), h, rfl⟩)

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] in
theorem SqCvNice.marginal {f : X × Y → ℝ} (hf : SqCvNice f)
    (ν : Measure Y) [IsAddHaarMeasure ν] :
    SqCvNice (fun x => ∫ y, f (x,y) ∂ν) := by
  have hc : IsCompact (tsupport f) := hf.2.1
  refine ⟨?_, ?_, fun x => integral_nonneg (fun y => hf.2.2 _)⟩
  · have he (x : X) : (∫ y in Prod.snd '' tsupport f, f (x,y) ∂ν) = ∫ y, f (x,y) ∂ν :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        image_eq_zero_of_notMem_tsupport (fun h => hy ⟨(x,y), h, rfl⟩)
    simp_rw [← he]
    exact continuous_parametric_integral_of_continuous (f := fun x y => f (x,y)) hf.1
      (hc.image continuous_snd)
  · apply HasCompactSupport.intro (hc.image continuous_fst)
    intro x hx
    have hz (y : Y) : f (x,y) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx ⟨(x,y), h, rfl⟩)
    simp [hz]

theorem SqCvMidpoint.prod {μ : Measure X} {ν : Measure Y}
    [IsAddHaarMeasure μ] [IsAddHaarMeasure ν] (hx : SqCvMidpoint μ) (hy : SqCvMidpoint ν) :
    SqCvMidpoint (μ.prod ν) := by
  intro f g k hf hg hk hmid
  rw [integral_prod f (hf.integrable _), integral_prod g (hg.integrable _),
    integral_prod k (hk.integrable _)]
  refine hx _ _ _ (hf.marginal ν) (hg.marginal ν) (hk.marginal ν) (fun x y => ?_)
  exact hy _ _ _ (hf.slice x) (hg.slice y) (hk.slice _) (fun s t => hmid (x,s) (y,t))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem SqCvMidpoint.transfer {μ : Measure X} [IsAddHaarMeasure μ] (hx : SqCvMidpoint μ)
    (e : X ≃L[ℝ] Y) (ν : Measure Y) [IsAddHaarMeasure ν] : SqCvMidpoint ν := by
  intro f g k hf hg hk hmid
  let c : ℝ := addHaarScalarFactor ν (μ.map e)
  have he {p : Y → ℝ} (hp : SqCvNice p) :
      (∫ y, p y ∂ν) = c * (∫ x, p (e x) ∂μ) := by
    rw [integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport ν (μ.map e) hp.1 hp.2.1,
      integral_smul_nnreal_measure, integral_map e.continuous.aemeasurable hp.1.aestronglyMeasurable]
    rfl
  have hc {p : Y → ℝ} (hp : SqCvNice p) : SqCvNice (fun x => p (e x)) :=
    ⟨hp.1.comp e.continuous, hp.2.1.comp_homeomorph e.toHomeomorph, fun x => hp.2.2 _⟩
  have h := hx _ _ _ (hc hf) (hc hg) (hc hk) (fun x y => by
    rw [map_smul, map_add]
    exact hmid _ _)
  rw [he hf, he hg, he hk, mul_mul_mul_comm, mul_pow, ← pow_two]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem SqCv_mid_fin (n : ℕ) : SqCvMidpoint (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero =>
    intro f g k hf hg hk hmid
    let c := (volume : Measure (Fin 0 → ℝ)).real univ
    have he (p : (Fin 0 → ℝ) → ℝ) : (∫ x, p x) = c * p 0 := by
      have hp : p = fun _ => p 0 := funext (fun x => congrArg p (Subsingleton.elim _ _))
      conv_lhs => rw [hp]
      rw [integral_const, smul_eq_mul]
    rw [he f, he g, he k, mul_mul_mul_comm, mul_pow, ← pow_two]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa using hmid 0 0
  | succ n ih =>
    have hd : Module.finrank ℝ ((Fin n → ℝ) × ℝ) = Module.finrank ℝ (Fin (n+1) → ℝ) := by
      simp [Module.finrank_prod]
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n+1) → ℝ) :=
      ContinuousLinearEquiv.ofFinrankEq hd
    exact (ih.prod SqCv_mid_line).transfer e _

theorem SqCv_midpoint (μ : Measure X) [IsAddHaarMeasure μ] : SqCvMidpoint μ :=
  (SqCv_mid_fin (Module.finrank ℝ X)).transfer
    (ContinuousLinearEquiv.ofFinrankEq (by simp)) μ

end




section
open Finset MeasureTheory


structure SqCvShape (a Λ δ : ℝ) (K : ℝ → ℝ) : Prop where
  cont : Continuous K
  even : ∀ x, K (-x) = K x
  pos : ∀ x, |x| < 1/2 → 0 < K x
  edge : ∀ x, |x| = 1/2 → K x = 0
  gap : ∀ x y, |y+x| < 1/2 → |y-x| < 1/2 →
    a*x^2 ≤ 2*Real.log (K y) - Real.log (K (y+x)) - Real.log (K (y-x))
  gain : ∀ x y, |y+x| < 1/2 → |y-x| < 1/2 → |x| ≤ δ → |y| ≤ δ →
    (1+2*Λ)*a*x^2 ≤ 2*Real.log (K y) - Real.log (K (y+x)) - Real.log (K (y-x))

noncomputable def SqCvCut (K : ℝ → ℝ) (x : ℝ) : ℝ := if |x| ≤ 1/2 then K x else 0

variable {a Λ δ : ℝ} {K : ℝ → ℝ}

theorem SqCvShape.cut_cont (h : SqCvShape a Λ δ K) : Continuous (SqCvCut K) :=
  h.cont.if_le continuous_const continuous_id.abs continuous_const h.edge

theorem SqCvShape.cut_even (h : SqCvShape a Λ δ K) (x : ℝ) :
    SqCvCut K (-x) = SqCvCut K x := by simp [SqCvCut, h.even]

theorem SqCvCut_inside (K : ℝ → ℝ) {x : ℝ} (hx : |x| < 1/2) :
    SqCvCut K x = K x := ite_eq_left hx.le

theorem SqCvShape.cut_zero (h : SqCvShape a Λ δ K) {x : ℝ} (hx : 1/2 ≤ |x|) :
    SqCvCut K x = 0 := by
  rcases hx.eq_or_lt with he | hl
  · rw [SqCvCut, h.edge x he.symm, ite_self]
  · exact ite_eq_right hl.not_ge

theorem SqCvShape.cut_nonneg (h : SqCvShape a Λ δ K) (x : ℝ) : 0 ≤ SqCvCut K x := by
  rcases lt_or_ge |x| (1/2) with hl | hl
  · rw [SqCvCut_inside K hl]
    exact (h.pos x hl).le
  · rw [h.cut_zero hl]

theorem SqCvShape.cut_ne (h : SqCvShape a Λ δ K) {x : ℝ} (hx : SqCvCut K x ≠ 0) :
    |x| < 1/2 :=
  lt_of_not_ge (fun hn => hx (h.cut_zero hn))

theorem SqCv_inside_mid {x y : ℝ} (h1 : |y+x| < 1/2) (h2 : |y-x| < 1/2) :
    |y| < 1/2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp h1
  obtain ⟨hl', hr'⟩ := abs_lt.mp h2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem SqCvShape.exp_bound (h : SqCvShape a Λ δ K) {x y b : ℝ}
    (h1 : |y+x| < 1/2) (h2 : |y-x| < 1/2)
    (hb : b ≤ 2*Real.log (K y) - Real.log (K (y+x)) - Real.log (K (y-x))) :
    SqCvCut K (y+x) * SqCvCut K (y-x) ≤ (SqCvCut K y)^2 * Real.exp (-b) := by
  have hm := SqCv_inside_mid h1 h2
  rw [SqCvCut_inside K h1, SqCvCut_inside K h2, SqCvCut_inside K hm]
  have hle : Real.log (K (y+x)) + Real.log (K (y-x)) ≤
      Real.log (K y) + Real.log (K y) + -b := by linarith
  have he := Real.exp_le_exp.mpr hle
  rwa [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (h.pos _ h1),
    Real.exp_log (h.pos _ h2), Real.exp_log (h.pos _ hm), ← pow_two] at he

theorem SqCvShape.cut_gap (h : SqCvShape a Λ δ K) (x y : ℝ) :
    SqCvCut K (y+x) * SqCvCut K (y-x) ≤ (SqCvCut K y)^2 * Real.exp (-(a*x^2)) := by
  by_cases h1 : |y+x| < 1/2
  · by_cases h2 : |y-x| < 1/2
    · exact h.exp_bound h1 h2 (h.gap x y h1 h2)
    · rw [h.cut_zero (not_lt.mp h2), mul_zero]
      positivity
  · rw [h.cut_zero (not_lt.mp h1), zero_mul]
    positivity

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {F : ι → ℝ → ℝ}

noncomputable def SqCvShift (F : ι → ℝ → ℝ) (z : ι → ℝ) (y : V) : ℝ :=
  ∏ i, SqCvCut (F i) (y.val i - z i)

theorem SqCv_shift_ne (h : ∀ i, SqCvShape a Λ δ (F i)) {z : ι → ℝ} {y : V}
    (hy : SqCvShift F z y ≠ 0) (i : ι) : |y.val i - z i| < 1/2 :=
  (h i).cut_ne (prod_ne_zero_iff.mp hy i (mem_univ i))

theorem SqCv_shift_nice (h : ∀ i, SqCvShape a Λ δ (F i)) (z : ι → ℝ) :
    SqCvNice (SqCvShift (V := V) F z) := by
  refine ⟨continuous_finsetProd _ (fun i _ =>
    (h i).cut_cont.comp (((continuous_apply i).comp continuous_subtype_val).sub continuous_const)),
    ?_, fun y => prod_nonneg (fun i _ => (h i).cut_nonneg _)⟩
  apply HasCompactSupport.intro (isCompact_closedBall (0 : V) (1/2+‖z‖))
  intro y hy
  by_contra hn
  apply hy
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖y.val‖ ≤ 1/2 + ‖z‖
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hl : ‖y.val i - z i‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs]
    exact (SqCv_shift_ne h hn i).le
  exact (norm_le_norm_sub_add (y.val i) (z i)).trans (add_le_add hl (norm_le_pi_norm z i))

theorem SqCv_shift_even (h : ∀ i, SqCvShape a Λ δ (F i)) (z : ι → ℝ) (y : V) :
    SqCvShift F (-z) (-y) = SqCvShift F z y := by
  apply prod_congr rfl
  intro i _
  change SqCvCut (F i) (-y.val i - -z i) = _
  rw [neg_sub_neg, ← neg_sub, (h i).cut_even]

theorem SqCv_shift_origin_pos (h : ∀ i, SqCvShape a Λ δ (F i)) :
    0 < SqCvShift F 0 (0 : V) := by
  apply prod_pos
  intro i _
  change 0 < SqCvCut (F i) (0-0)
  rw [sub_zero, SqCvCut_inside _ (by norm_num : |(0 : ℝ)| < 1/2)]
  exact (h i).pos _ (by norm_num)

theorem SqCv_shift_integral_pos (h : ∀ i, SqCvShape a Λ δ (F i)) (μ : Measure V)
    [μ.IsAddHaarMeasure] : 0 < ∫ y, SqCvShift F 0 y ∂μ := by
  have hn := SqCv_shift_nice (V := V) h 0
  exact integral_pos_of_integrable_nonneg_nonzero hn.1 (hn.integrable μ) hn.2.2
    (SqCv_shift_origin_pos h).ne'

end




section
open Finset

noncomputable def SqCvWave (x : ℝ) : ℂ :=
  Complex.exp (((x * Real.pi : ℝ) : ℂ) * Complex.I)

theorem SqCvWave_zero : SqCvWave 0 = 1 := by simp [SqCvWave]

theorem SqCvWave_one : SqCvWave 1 = -1 := by simp [SqCvWave, Complex.exp_pi_mul_I]

theorem SqCvWave_norm (x : ℝ) : ‖SqCvWave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem SqCvWave_add (x y : ℝ) : SqCvWave (x+y) = SqCvWave x * SqCvWave y := by
  simp only [SqCvWave, add_mul, Complex.ofReal_add, Complex.exp_add]

theorem SqCvWave_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    SqCvWave (∑ i ∈ s, x i) = ∏ i ∈ s, SqCvWave (x i) := by
  simp only [SqCvWave, sum_mul, Complex.ofReal_sum, Complex.exp_sum]

theorem SqCvWave_even (n : ℤ) (hn : (2 : ℤ) ∣ n) : SqCvWave n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  unfold SqCvWave
  push_cast
  rw [show 2*(k : ℂ) * ↑Real.pi * Complex.I = (k : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem SqCvWave_eq {m n : ℤ} (h : (2 : ℤ) ∣ m - n) : SqCvWave m = SqCvWave n := by
  have hh : (m : ℝ) = ((m-n : ℤ) : ℝ) + n := by push_cast; ring
  rw [hh, SqCvWave_add, SqCvWave_even _ h, one_mul]

theorem SqCvWave_continuous : Continuous SqCvWave := by unfold SqCvWave; fun_prop

def SqCvBand (q : ℤ) (h : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℂ) (e : Fin n → ℤ),
    (∀ i, |e i| ≤ (h : ℤ) ∧ (2 : ℤ) ∣ q-e i) ∧
    ∀ x : ℝ, (f x : ℂ) = ∑ i, c i * SqCvWave ((e i : ℝ)*x)

variable {q r : ℤ} {h k : ℕ} {f g : ℝ → ℝ}

theorem SqCvBand.of_finite {J : Type*} [Fintype J] (c : J → ℂ) (e : J → ℤ)
    (he : ∀ i, |e i| ≤ (h : ℤ) ∧ (2 : ℤ) ∣ q-e i)
    (hf : ∀ x : ℝ, (f x : ℂ) = ∑ i, c i * SqCvWave ((e i : ℝ)*x)) :
    SqCvBand q h f := by
  let d := (Fintype.equivFin J).symm
  exact ⟨_, c ∘ d, e ∘ d, fun i => he _, fun x =>
    (hf x).trans (d.sum_comp (fun i => c i * SqCvWave ((e i : ℝ)*x))).symm⟩

theorem SqCvBand.widen (hf : SqCvBand q h f) (hk : h ≤ k) (hr : (2 : ℤ) ∣ r-q) :
    SqCvBand r k f := by
  obtain ⟨n, c, e, he, hx⟩ := hf
  refine ⟨n, c, e, fun i => ?_, hx⟩
  have := he i
  omega

theorem SqCvBand.const (c : ℝ) : SqCvBand 0 0 (fun _ => c) := by
  refine ⟨1, fun _ => c, fun _ => 0, by simp, fun x => ?_⟩
  simp [SqCvWave_zero]

theorem SqCvBand.cos (h : ℕ) :
    SqCvBand (h : ℤ) h (fun x => Real.cos ((h : ℝ)*Real.pi*x)) := by
  refine ⟨2, fun _ => 1/2, ![(h : ℤ),-(h : ℤ)], ?_, fun x => ?_⟩
  · intro i
    fin_cases i <;> norm_num
    omega
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_natCast, Int.cast_neg, SqCvWave, Complex.ofReal_cos, Complex.cos]
    rw [show (h : ℝ)*x*Real.pi = h*Real.pi*x by ring,
      show -(h : ℝ)*x*Real.pi = -(h*Real.pi*x) by ring, Complex.ofReal_neg]
    ring

theorem SqCvBand.scale (hf : SqCvBand q h f) (r : ℝ) :
    SqCvBand q h (fun x => r*f x) := by
  obtain ⟨n, c, e, he, hx⟩ := hf
  exact ⟨n, fun i => r*c i, e, he, by simp [hx, mul_sum, mul_assoc]⟩

theorem SqCvBand.add (hf : SqCvBand q h f) (hg : SqCvBand q h g) :
    SqCvBand q h (fun x => f x + g x) := by
  obtain ⟨n, c, e, he, hx⟩ := hf
  obtain ⟨m, b, d, hd, hy⟩ := hg
  refine SqCvBand.of_finite (Sum.elim c b) (Sum.elim e d) ?_ ?_
  · rintro (i | j)
    · exact he i
    · exact hd j
  · intro x
    simp [Fintype.sum_sum_type, hx, hy]

theorem SqCvBand.mul (hf : SqCvBand q h f) (hg : SqCvBand r k g) :
    SqCvBand (q+r) (h+k) (fun x => f x * g x) := by
  obtain ⟨n, c, e, he, hx⟩ := hf
  obtain ⟨m, b, d, hd, hy⟩ := hg
  refine SqCvBand.of_finite (fun p : Fin n × Fin m => c p.1*b p.2)
    (fun p => e p.1 + d p.2) ?_ ?_
  · rintro ⟨i,j⟩
    have := he i
    have := hd j
    dsimp
    constructor
    · exact le_trans (abs_add_le _ _) (by omega)
    · omega
  · intro x
    rw [Complex.ofReal_mul, hx, hy, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Int.cast_add, add_mul, SqCvWave_add]
    ring

theorem SqCvBand.pow (hf : SqCvBand q h f) (n : ℕ) :
    SqCvBand ((n : ℤ)*q) (n*h) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using SqCvBand.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hf

theorem SqCvBand.prod {ι : Type*} (s : Finset ι) {p : ι → ℝ → ℝ} {w : ι → ℕ}
    (hp : ∀ i ∈ s, SqCvBand 0 (w i) (p i)) :
    SqCvBand 0 (∑ i ∈ s, w i) (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SqCvBand.const 1
  | @insert i s hi ih =>
    simpa [sum_insert hi, prod_insert hi] using (hp i (mem_insert_self _ _)).mul
      (ih (fun j hj => hp j (mem_insert_of_mem hj)))

theorem SqCvBand.shift (hf : SqCvBand q h f) (x : ℝ) (m : ℤ) :
    (f (x + m) : ℂ) = (f x : ℂ) * SqCvWave ((q*m : ℤ) : ℝ) := by
  obtain ⟨n, c, e, he, hx⟩ := hf
  rw [hx, hx, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_add, SqCvWave_add, ← Int.cast_mul, mul_assoc]
  have hh : (2 : ℤ) ∣ q*m - e i*m := by
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (he i).2 _
  rw [SqCvWave_eq hh]

theorem SqCvBand.abs_shift (hf : SqCvBand q h f) (x : ℝ) (m : ℤ) :
    |f (x+m)| = |f x| := by
  simpa only [norm_mul, SqCvWave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    using congrArg (fun z : ℂ => ‖z‖) (hf.shift x m)

end




section
open Finset

noncomputable def SqCvFejer (J : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range J, ((J : ℝ) - i) * Real.cos (((i : ℝ) + 1)*t)

theorem SqCvFejer_succ (J : ℕ) (t : ℝ) :
    SqCvFejer (J+1) t = SqCvFejer J t +
      ∑ i ∈ range (J+1), Real.cos (((i : ℝ)+1)*t) := by
  unfold SqCvFejer
  rw [sum_range_succ, sum_range_succ (f := fun i => Real.cos (((i : ℝ)+1)*t))]
  have hh : ∑ i ∈ range J, (((J+1 : ℕ) : ℝ)-i) * Real.cos (((i : ℝ)+1)*t) =
      (∑ i ∈ range J, ((J : ℝ)-i) * Real.cos (((i : ℝ)+1)*t)) +
        ∑ i ∈ range J, Real.cos (((i : ℝ)+1)*t) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [hh]
  push_cast
  ring

theorem SqCvFejer_cross (J : ℕ) (t : ℝ) :
    (∑ i ∈ range J, Real.cos ((i : ℝ)*t)) * Real.cos ((J : ℝ)*t) +
      (∑ i ∈ range J, Real.sin ((i : ℝ)*t)) * Real.sin ((J : ℝ)*t) =
        ∑ i ∈ range J, Real.cos (((i : ℝ)+1)*t) := by
  rw [sum_mul, sum_mul, ← sum_add_distrib,
    ← sum_range_reflect (fun i => Real.cos (((i : ℝ)+1)*t)) J]
  apply sum_congr rfl
  intro i hi
  rw [← Real.cos_sub, ← Real.cos_neg]
  congr 1
  have ht := mem_range.mp hi
  rw [Nat.cast_sub (show i ≤ J-1 by omega), Nat.cast_sub (show 1 ≤ J by omega)]
  push_cast
  ring

theorem SqCvFejer_square (J : ℕ) (t : ℝ) :
    (∑ i ∈ range (J+1), Real.cos ((i : ℝ)*t))^2 +
      (∑ i ∈ range (J+1), Real.sin ((i : ℝ)*t))^2 =
        (J : ℝ)+1+2*SqCvFejer J t := by
  induction J with
  | zero => simp [SqCvFejer]
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ (f := fun i => Real.sin ((i : ℝ)*t)), SqCvFejer_succ]
    have hc := SqCvFejer_cross (J+1) t
    have hu := Real.sin_sq_add_cos_sq (((J+1 : ℕ) : ℝ)*t)
    rw [Nat.cast_succ] at hc hu ⊢
    linarith only [ih, hc, hu]

theorem SqCvFejer_lower (J : ℕ) (t : ℝ) : -((J : ℝ)+1)/2 ≤ SqCvFejer J t := by
  have hh : 0 ≤ (J : ℝ)+1+2*SqCvFejer J t := by
    rw [← SqCvFejer_square]
    positivity
  linarith

theorem SqCvFejer_zero (J : ℕ) : SqCvFejer J 0 = (J : ℝ)*(J+1)/2 := by
  have h := SqCvFejer_square J 0
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, sum_const_zero, sum_const,
    card_range, nsmul_eq_mul, Nat.cast_succ, mul_one] at h
  linarith only [h]

theorem SqCvFejer_continuous (J : ℕ) : Continuous (SqCvFejer J) := by
  unfold SqCvFejer
  fun_prop

theorem SqCvFejer_local (J : ℕ) (hJ : 0 < (J : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| ≤ 2*δ →
      (J : ℝ)^2/4 ≤ SqCvFejer J (2*Real.pi*x) := by
  have h0 : (J : ℝ)^2/4 < SqCvFejer J (2*Real.pi*0) := by
    rw [mul_zero, SqCvFejer_zero]
    nlinarith
  have hc : Continuous (fun x => SqCvFejer J (2*Real.pi*x)) :=
    (SqCvFejer_continuous J).comp (by fun_prop)
  have hopen := isOpen_lt (continuous_const (y := (J : ℝ)^2/4)) hc
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨r/4, by positivity, fun x hx => le_of_lt (hball ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  linarith

theorem SqCv_harmonic_bound (N : ℕ) (hN : 0 < (N : ℝ)) :
    (∑ i ∈ range (N^4), ((i : ℝ)+1)⁻¹) ≤ 4*(N : ℝ) := by
  have hh := harmonic_le_one_add_log (N^4)
  unfold harmonic at hh
  push_cast at hh
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith [Real.log_le_sub_one_of_pos hN]

end




section
open Finset

noncomputable def SqCvCount (J : ℕ) (B : ℝ) (i : ℕ) : ℕ :=
  ⌊B*((J : ℝ)-i)/((i : ℝ)+1)^2⌋₊

def SqCvDegree (J : ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range J, b i * (2*(i+1))

noncomputable def SqCvRate (c t : ℝ) := c * Real.cos t / (1 + c * Real.cos t)

noncomputable def SqCvExtra (J : ℕ) (b : ℕ → ℕ) (c t : ℝ) : ℝ :=
  ∑ i ∈ range J, (b i : ℝ) * ((i : ℝ)+1)^2 * SqCvRate c (((i : ℝ)+1)*t)

variable {J i N : ℕ} {B c : ℝ}

theorem SqCv_count_range (hB : 0 ≤ B) (hi : i ∈ range J) :
    (SqCvCount J B i : ℝ) * ((i : ℝ)+1)^2 ≤ B*((J : ℝ)-i) ∧
    B*((J : ℝ)-i) ≤ (SqCvCount J B i : ℝ) * ((i : ℝ)+1)^2 + (J : ℝ)^2 := by
  have h1 : (i : ℝ) + 1 ≤ J := by exact_mod_cast (mem_range.mp hi)
  have h2 : (0 : ℝ) < ((i : ℝ)+1)^2 := by positivity
  have h3 : 0 ≤ B*((J : ℝ)-i)/((i : ℝ)+1)^2 :=
    div_nonneg (mul_nonneg hB (by linarith)) h2.le
  unfold SqCvCount
  refine ⟨(le_div_iff₀ h2).mp (Nat.floor_le h3), ?_⟩
  have hh := (div_lt_iff₀ h2).mp (Nat.lt_floor_add_one (B*((J : ℝ)-i)/((i : ℝ)+1)^2))
  linarith [pow_le_pow_left₀ (by positivity) h1 2]

theorem SqCv_degree_bound (hN : 0 < (N : ℝ)) (hB : 0 ≤ B) :
    (SqCvDegree (N^4) (SqCvCount (N^4) B) : ℝ) ≤ 8*B*((N^4 : ℕ) : ℝ)*N := by
  let J := N^4
  have hh (i : ℕ) (hi : i ∈ range J) :
      ((SqCvCount J B i * (2*(i+1)) : ℕ) : ℝ) ≤ 2*B*J*((i : ℝ)+1)⁻¹ := by
    have hc := (SqCv_count_range hB hi).1
    have h' : (SqCvCount J B i : ℝ) * ((i : ℝ)+1)^2 ≤ B*J := by
      exact hc.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) hB)
    push_cast
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [h']
  unfold SqCvDegree
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum hh)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (SqCv_harmonic_bound N hN)
    (by positivity : 0 ≤ 2*B*(J : ℝ))).trans_eq (by dsimp [J]; ring)

theorem SqCv_cos_den (hc : 0 ≤ c) (hc' : c ≤ 1/2) (t : ℝ) :
    1/2 ≤ 1 + c * Real.cos t := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hc]

theorem SqCv_rate_lower (hc : 0 ≤ c) (hc' : c ≤ 1/2) (t : ℝ) :
    c * Real.cos t - 2*c^2 ≤ SqCvRate c t := by
  have h1 := SqCv_cos_den hc hc' t
  have h2 : (c * Real.cos t)^2 ≤ c^2 := by
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  unfold SqCvRate
  apply (le_div_iff₀ (by linarith : 0 < 1 + c * Real.cos t)).mpr
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]

theorem SqCv_count_rate (hB : 0 ≤ B) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hi : i ∈ range J) (t : ℝ) :
    B*c*(((J : ℝ)-i)*Real.cos t) - (2*c^2*B*J + (J : ℝ)^2) ≤
      (SqCvCount J B i : ℝ)*((i : ℝ)+1)^2*SqCvRate c t := by
  let p := (SqCvCount J B i : ℝ)*((i : ℝ)+1)^2
  let w := B*((J : ℝ)-i)
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨(hpw : p ≤ w), (hwp : w ≤ p + (J : ℝ)^2)⟩ := SqCv_count_range hB hi
  have hp' : p ≤ B*J := hpw.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg i)) hB)
  have hhi : c*Real.cos t ≤ 1 :=
    (mul_le_of_le_one_right hc (Real.cos_le_one _)).trans (by linarith)
  have hd : (w-p)*(c*Real.cos t) ≤ (J : ℝ)^2 :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hpw) hhi).trans (by linarith)
  have h1 := mul_le_mul_of_nonneg_left (SqCv_rate_lower hc hc' t) hp
  have h2 := mul_le_mul_of_nonneg_left hp' (sq_nonneg c)
  change _ ≤ p * SqCvRate c t
  unfold w at hd
  linarith only [hd, h1, h2]

theorem SqCv_extra_lower (hB : 0 ≤ B) (hc : 0 ≤ c) (hc' : c ≤ 1/2) (J : ℕ) (t : ℝ) :
    B*c*SqCvFejer J t - (2*c^2*B*(J : ℝ)^2 + (J : ℝ)^3) ≤
      SqCvExtra J (SqCvCount J B) c t := by
  have hh := sum_le_sum (s := range J) (fun i hi =>
    SqCv_count_rate hB hc hc' hi (((i : ℝ)+1)*t))
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold SqCvFejer
  ring

end




section

structure SqCvPlan (a Λ δ : ℝ) (J : ℕ) (b : ℕ → ℕ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  half : c ≤ 1/2
  degree : (SqCvDegree J b : ℝ) ≤ a/8
  lower : ∀ t, -(a/100) ≤ SqCvExtra J b c t
  upperGain : ∀ x, |x| ≤ 2*δ → (1+2*Λ)*a ≤ SqCvExtra J b c (2*Real.pi*x)

variable {a Λ δ B c : ℝ} {J N : ℕ}

theorem SqCv_extra_range (ha : 0 ≤ a) (hΛ : 1 ≤ Λ) (hN : 8000*(1+2*Λ) ≤ (N : ℝ))
    (hJ : 1 ≤ (J : ℝ)) (hB : 0 ≤ B) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (h1 : B*c*(J : ℝ)^2 = a*N/1000) (h2 : c^2*(J : ℝ) = 1)
    (h3 : B*(J : ℝ) ≤ a/1000) (h4 : (J : ℝ)^3 ≤ a/1000)
    (t : ℝ) :
    -(a/100) ≤ SqCvExtra J (SqCvCount J B) c t ∧
    ((J : ℝ)^2/4 ≤ SqCvFejer J t → (1+2*Λ)*a ≤ SqCvExtra J (SqCvCount J B) c t) := by
  have he := SqCv_extra_lower hB hc hc' J t
  have herr : 2*c^2*B*(J : ℝ)^2 = 2*B*(J : ℝ) := by
    linear_combination 2*B*(J : ℝ)*h2
  rw [herr] at he
  constructor
  · have hh : -(J : ℝ) ≤ SqCvFejer J t := by linarith [SqCvFejer_lower J t]
    have hb : B*c*(J : ℝ) ≤ a/1000 :=
      (show B*c*(J : ℝ) ≤ B*(J : ℝ) from mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hB (by linarith)) (Nat.cast_nonneg _)).trans h3
    have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg hB hc)
    linarith only [hu, hb, h3, h4, he, ha]
  · intro hh
    have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg hB hc)
    have hna := mul_le_mul_of_nonneg_right hN ha
    have hla := mul_le_mul_of_nonneg_right hΛ ha
    linarith only [hu, hna, hla, h1, h3, h4, ha, he]

theorem SqCv_make_plan (hΛ : 1 ≤ Λ) (hN : 8000*(1+2*Λ) ≤ (N : ℝ))
    (hd : ∀ x : ℝ, |x| ≤ 2*δ →
      ((N^4 : ℕ) : ℝ)^2/4 ≤ SqCvFejer (N^4) (2*Real.pi*x))
    (ha : 1000*((N^4 : ℕ) : ℝ)^3 ≤ a) :
    ∃ (b : ℕ → ℕ) (u : ℝ), SqCvPlan a Λ δ (N^4) b u := by
  let J := N^4
  let B := a / (1000 * (J : ℝ) * N)
  let c := 1 / (N : ℝ)^2
  have hn : 2 ≤ (N : ℝ) := by linarith
  have hn' : 0 < (N : ℝ) := by linarith
  have hj : 1 ≤ (J : ℝ) := by
    dsimp [J]
    rw [Nat.cast_pow]
    exact one_le_pow₀ (by linarith)
  have hj' : 0 < (J : ℝ) := by linarith
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have hb : 0 ≤ B := by unfold B; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hc' : c ≤ 1/2 := by
    unfold c
    field_simp
    nlinarith
  have h1 : B*c*(J : ℝ)^2 = a*N/1000 := by
    dsimp [B, c, J]
    rw [Nat.cast_pow]
    field_simp
  have h2 : c^2*(J : ℝ) = 1 := by
    dsimp [c, J]
    rw [Nat.cast_pow]
    field_simp
  have he : B*J*N = a/1000 := by
    dsimp [B]
    field_simp
  have h3 : B*(J : ℝ) ≤ a/1000 :=
    (le_mul_of_one_le_right (mul_nonneg hb hj'.le) (by linarith : 1 ≤ (N : ℝ))).trans_eq he
  have h4 : (J : ℝ)^3 ≤ a/1000 := by dsimp [J]; linarith
  have hr := SqCv_extra_range ha' hΛ hN hj hb hc hc' h1 h2 h3 h4
  refine ⟨SqCvCount J B, c, hc, hc', ?_, fun t => (hr t).1, fun x hx => (hr _).2 (hd x hx)⟩
  apply (SqCv_degree_bound hn' hb).trans
  change 8*B*(J : ℝ)*N ≤ a/8
  linarith only [he, ha']

theorem SqCv_plans (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ h₀ : ℕ, ∀ h : ℕ, h₀ ≤ h →
      ∃ (J : ℕ) (b : ℕ → ℕ) (c : ℝ), SqCvPlan h Λ δ J b c := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8000*(1+2*Λ))
  have hN' : 0 < (N : ℝ) := by linarith
  obtain ⟨δ, hd, hh⟩ := SqCvFejer_local (N^4) (by rw [Nat.cast_pow]; positivity)
  obtain ⟨h₀, h₀'⟩ := exists_nat_gt (1000*((N^4 : ℕ) : ℝ)^3)
  exact ⟨δ, hd, h₀, fun h hle =>
    ⟨N^4, SqCv_make_plan hΛ hN.le hh (h₀'.le.trans (Nat.cast_le.mpr hle))⟩⟩

theorem SqCv_base_parity (h : ℕ) (hh : 6 ≤ h) (q : ℤ) :
    ∃ r : ℕ, 0 < r ∧ (h : ℝ)/3 ≤ r ∧ 4*r ≤ 3*h ∧ (2 : ℤ) ∣ q-r := by
  have hh' (r : ℕ) (hr : h/2 ≤ r) : (h : ℝ)/3 ≤ r := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (show h ≤ r * 3 by omega)
  by_cases hp : (2 : ℤ) ∣ q-((h/2 : ℕ) : ℤ)
  · exact ⟨h/2, by omega, hh' _ le_rfl, by omega, hp⟩
  · exact ⟨h/2+1, by omega, hh' _ (by omega), by omega, by omega⟩

end




section
open Finset

def SqCvCurv (D : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  ∃ d dd : ℝ → ℝ, ∀ x ∈ D, HasDerivAt f (d x) x ∧ HasDerivAt d (dd x) x ∧ g x ≤ dd x

variable {D : Set ℝ} {f g p q : ℝ → ℝ}

theorem SqCvCurv.add (hf : SqCvCurv D f g) (hp : SqCvCurv D p q) :
    SqCvCurv D (fun x => f x + p x) (fun x => g x + q x) := by
  obtain ⟨d, dd, hd⟩ := hf
  obtain ⟨k, kk, hk⟩ := hp
  refine ⟨fun x => d x+k x, fun x => dd x+kk x, fun x hx => ?_⟩
  exact ⟨(hd x hx).1.add (hk x hx).1, (hd x hx).2.1.add (hk x hx).2.1, add_le_add (hd x hx).2.2 (hk x hx).2.2⟩

theorem SqCvCurv.scale (hf : SqCvCurv D f g) {c : ℝ} (hc : 0 ≤ c) :
    SqCvCurv D (fun x => c*f x) (fun x => c*g x) := by
  obtain ⟨d, dd, hd⟩ := hf
  refine ⟨fun x => c*d x, fun x => c*dd x, fun x hx => ?_⟩
  exact ⟨(hd x hx).1.const_mul _, (hd x hx).2.1.const_mul _,
    mul_le_mul_of_nonneg_left (hd x hx).2.2 hc⟩

theorem SqCvCurv.sum {ι : Type*} (s : Finset ι) {F G : ι → ℝ → ℝ}
    (h : ∀ i, SqCvCurv D (F i) (G i)) :
    SqCvCurv D (fun x => ∑ i ∈ s, F i x) (fun x => ∑ i ∈ s, G i x) := by
  unfold SqCvCurv at h
  choose d dd hd using h
  refine ⟨fun x => ∑ i ∈ s, d i x, fun x => ∑ i ∈ s, dd i x, fun x hx => ?_⟩
  exact ⟨HasDerivAt.fun_sum (fun i _ => (hd i x hx).1),
    HasDerivAt.fun_sum (fun i _ => (hd i x hx).2.1),
    sum_le_sum (fun i _ => (hd i x hx).2.2)⟩

theorem SqCvCurv.weaken (hf : SqCvCurv D f g) (hp : ∀ x ∈ D, p x ≤ g x) :
    SqCvCurv D f p := by
  obtain ⟨d, dd, hd⟩ := hf
  exact ⟨d, dd, fun x hx => ⟨(hd x hx).1, (hd x hx).2.1, (hp x hx).trans (hd x hx).2.2⟩⟩

theorem SqCvCurv.gap (hf : SqCvCurv D f g) {S : Set ℝ} (hS : S ⊆ D)
    (hc : Convex ℝ S) {a : ℝ} (ha : ∀ x ∈ S, a ≤ g x)
    {x y : ℝ} (hp : y+x ∈ S) (hm : y-x ∈ S) :
    a*x^2 ≤ f (y+x) + f (y-x) - 2*f y := by
  obtain ⟨d, dd, hd⟩ := hf
  have hq (t : ℝ) : HasDerivAt (fun z => a*z^2/2) (a*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul a).div_const 2 using 1
    norm_num
    ring
  have hk (t : ℝ) : HasDerivAt (fun z => a*z) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have hz (t : ℝ) (ht : t ∈ S) :
      HasDerivAt (fun z => f z-a*z^2/2) (d t-a*t) t :=
    (hd t (hS ht)).1.sub (hq t)
  have hc' : ConvexOn ℝ S (fun z => f z-a*z^2/2) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg hc
      (f' := fun t => d t - a*t) (f'' := fun t => dd t - a)
    · exact fun t ht => (hz t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hz t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => ((hd t (hS (interior_subset ht))).2.1.sub (hk t)).hasDerivWithinAt
    · exact fun t ht => sub_nonneg.mpr ((ha t (interior_subset ht)).trans
        (hd t (hS (interior_subset ht))).2.2)
  have h := hc'.2 hp hm (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1:ℝ)/2*(y+x)+1/2*(y-x) = y by ring] at h
  linarith only [h]


theorem SqCv_curv_cos (p c w : ℝ) (hpos : ∀ x ∈ D, 0 < p+c*Real.cos (w*x)) :
    SqCvCurv D (fun x => -Real.log (p+c*Real.cos (w*x)))
      (fun x => w^2 * (c*Real.cos (w*x)/(p+c*Real.cos (w*x)))) := by
  let d (x : ℝ) := c*w*Real.sin (w*x) / (p+c*Real.cos (w*x))
  let dd (x : ℝ) := w^2*(c*Real.cos (w*x)/(p+c*Real.cos (w*x))) + (d x)^2
  refine ⟨d, dd, fun x hx => ?_⟩
  have hw : HasDerivAt (fun z => w*z) w x := by simpa using (hasDerivAt_id' x).const_mul w
  have hden := (hw.cos.const_mul c).const_add p
  have hn := (hpos x hx).ne'
  constructor
  · convert (hden.log hn).neg using 1
    unfold d
    ring
  · constructor
    · convert (hw.sin.const_mul (c*w)).fun_div hden hn using 1
      unfold dd d
      field_simp
      ring
    · exact le_add_of_nonneg_right (sq_nonneg _)

end




section
open Finset

noncomputable def SqCvOmega (i : ℕ) : ℝ := ((2*(i+1) : ℕ) : ℝ) * Real.pi

noncomputable def SqCvFactor (c : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  1 + c * Real.cos (SqCvOmega i*x)

noncomputable def SqCvKernel (J : ℕ) (b : ℕ → ℕ) (c : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  Real.cos (Real.pi*x)^r * ∏ i ∈ range J, SqCvFactor c i x ^ b i

noncomputable def SqCvPotential (J : ℕ) (b : ℕ → ℕ) (c : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  (r : ℝ) * (-Real.log (Real.cos (Real.pi*x))) +
    ∑ i ∈ range J, (b i : ℝ) * (-Real.log (SqCvFactor c i x))

variable {a Λ δ c : ℝ} {J r : ℕ} {b : ℕ → ℕ}

theorem SqCvFactor_pos (hc : 0 ≤ c) (hc' : c ≤ 1/2) (i : ℕ) (x : ℝ) :
    0 < SqCvFactor c i x :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (SqCv_cos_den hc hc' _)

theorem SqCv_base_pos {x : ℝ} (hx : |x| < 1/2) : 0 < Real.cos (Real.pi*x) := by
  apply Real.cos_pos_of_mem_Ioo
  rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos Real.pi_pos]
  linarith [mul_lt_mul_of_pos_left hx Real.pi_pos]

theorem SqCvKernel_pos (hc : 0 ≤ c) (hc' : c ≤ 1/2) {x : ℝ} (hx : |x| < 1/2) :
    0 < SqCvKernel J b c r x :=
  mul_pos (pow_pos (SqCv_base_pos hx) r)
    (prod_pos fun i _ => pow_pos (SqCvFactor_pos hc hc' i x) _)

theorem SqCvKernel_edge (hr : 0 < r) {x : ℝ} (hx : |x| = 1/2) :
    SqCvKernel J b c r x = 0 := by
  have hh : Real.cos (Real.pi*x) = 0 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1/2)).mp hx with rfl | rfl
    · rw [mul_one_div, Real.cos_pi_div_two]
    · rw [mul_neg, Real.cos_neg, mul_one_div, Real.cos_pi_div_two]
  rw [SqCvKernel, hh, zero_pow hr.ne', zero_mul]

theorem SqCvKernel_even (x : ℝ) : SqCvKernel J b c r (-x) = SqCvKernel J b c r x := by
  simp only [SqCvKernel, SqCvFactor, mul_neg, Real.cos_neg]

theorem SqCvKernel_continuous : Continuous (SqCvKernel J b c r) := by
  unfold SqCvKernel SqCvFactor
  fun_prop

theorem SqCvPotential_eq (hc : 0 ≤ c) (hc' : c ≤ 1/2) {x : ℝ} (hx : |x| < 1/2) :
    SqCvPotential J b c r x = -Real.log (SqCvKernel J b c r x) := by
  have hp (i : ℕ) (_ : i ∈ range J) : SqCvFactor c i x ^ b i ≠ 0 :=
    (pow_pos (SqCvFactor_pos hc hc' i x) (b i)).ne'
  unfold SqCvPotential SqCvKernel
  rw [Real.log_mul (pow_pos (SqCv_base_pos hx) _).ne' (prod_ne_zero_iff.mpr hp), Real.log_prod hp]
  simp only [Real.log_pow, mul_neg, sum_neg_distrib, neg_add]

theorem SqCvFactor_band (c : ℝ) (i : ℕ) :
    SqCvBand 0 (2*(i+1)) (SqCvFactor c i) := by
  apply SqCvBand.add
  · exact (SqCvBand.const 1).widen (Nat.zero_le _) (by simp)
  · exact ((SqCvBand.cos (2*(i+1))).scale c).widen le_rfl (by omega)

theorem SqCvKernel_band (J : ℕ) (b : ℕ → ℕ) (c : ℝ) (r : ℕ) :
    SqCvBand (r : ℤ) (r + SqCvDegree J b) (SqCvKernel J b c r) := by
  have hm : SqCvBand (r : ℤ) r (fun x => Real.cos (Real.pi*x)^r) := by
    simpa using (SqCvBand.cos 1).pow r
  have hx : SqCvBand 0 (SqCvDegree J b) (fun x => ∏ i ∈ range J, SqCvFactor c i x ^ b i) := by
    apply SqCvBand.prod (p := fun i x => SqCvFactor c i x ^ b i) (w := fun i => b i * (2*(i+1)))
    intro i _
    simpa using (SqCvFactor_band c i).pow (b i)
  simpa only [add_zero] using! hm.mul hx

theorem SqCv_base_curv :
    SqCvCurv {x : ℝ | |x| < 1/2} (fun x => -Real.log (Real.cos (Real.pi*x)))
      (fun _ => Real.pi^2) := by
  have h := SqCv_curv_cos (D := {x : ℝ | |x| < 1/2}) 0 1 Real.pi
    (fun x hx => by simpa using SqCv_base_pos hx)
  simp only [zero_add, one_mul] at h
  apply h.weaken
  intro x hx
  rw [div_self (SqCv_base_pos hx).ne', mul_one]

theorem SqCvFactor_curv (hc : 0 ≤ c) (hc' : c ≤ 1/2) (i : ℕ) :
    SqCvCurv {x : ℝ | |x| < 1/2} (fun x => -Real.log (SqCvFactor c i x))
      (fun x => (SqCvOmega i)^2 * SqCvRate c (SqCvOmega i*x)) :=
  SqCv_curv_cos 1 c (SqCvOmega i) (fun x _ => SqCvFactor_pos hc hc' i x)

theorem SqCvPotential_curv (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    SqCvCurv {x : ℝ | |x| < 1/2} (SqCvPotential J b c r)
      (fun x => Real.pi^2 * ((r : ℝ)+4*SqCvExtra J b c (2*Real.pi*x))) := by
  have hs := SqCvCurv.sum (range J) (fun i =>
    (SqCvFactor_curv hc hc' i).scale (Nat.cast_nonneg (b i)))
  have ht := (SqCv_base_curv.scale (Nat.cast_nonneg r)).add hs
  apply ht.weaken
  intro x _
  apply le_of_eq
  rw [SqCvExtra, mul_add, mul_comm (Real.pi^2) (r : ℝ), mul_sum, mul_sum]
  apply congrArg ((r : ℝ)*Real.pi^2 + ·)
  apply sum_congr rfl
  intro i _
  have he : SqCvOmega i*x = ((i : ℝ)+1)*(2*Real.pi*x) := by
    unfold SqCvOmega
    push_cast
    ring
  rw [he]
  unfold SqCvOmega
  push_cast
  ring

end
