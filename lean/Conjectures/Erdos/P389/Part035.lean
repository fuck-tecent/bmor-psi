import Conjectures.Erdos.P389.Part034


                
section
noncomputable section

open Filter
open scoped Classical

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dense_filter {α : Type*} (U : Ultrafilter α) (N : α → ℕ)
    (hN: Tendsto N (U : Filter α) atTop) (S : α → Finset ℕ)
    (hS : ∃ δ : ℝ, 0<δ ∧ ∀ᶠ X in (U : Filter α), δ * N X ≤ (S X).card) :
    ∃ V : Ultrafilter (α × ℕ), V.map Prod.fst = U ∧
      (∀ᶠ Xh in (V : Filter (α × ℕ)), Xh.2 ∈ S Xh.1) ∧
      (∀ P : α → ℕ → Prop, (∀ᶠ Xh in (V : Filter (α × ℕ)), P Xh.1 Xh.2) →
        ∃ δ : ℝ, 0<δ ∧ ∀ᶠ X in (U : Filter α), δ * N X ≤ ((S X).filter (P X)).card) := by
  let bad (E : Set (α × ℕ)) (X : α) := (S X).filter (fun h => (X,h) ∉ E)
  have hbad {E : Set (α × ℕ)} {X h} : h ∈ bad E X ↔ h ∈ S X ∧ (X,h) ∉ E :=
    Finset.mem_filter
  have hpos : ∀ᶠ X in (U : Filter α), 0 < (N X : ℝ) := by
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with X hX
    exact_mod_cast hX
  let L : Filter (α × ℕ) := {
    sets := {E | ∀ δ : ℝ, 0 < δ → ∀ᶠ X in (U : Filter α), ((bad E X).card : ℝ) < δ * N X}
    univ_sets := by
      intro δ hδ
      filter_upwards [hpos] with X hX
      simpa [bad] using mul_pos hδ hX
    sets_of_superset := by
      intro E F hE he δ hδ
      filter_upwards [hE δ hδ] with X hX
      have hh : bad F X ⊆ bad E X := by
        intro h hh
        obtain ⟨hS,hF⟩ := Finset.mem_filter.mp hh
        exact Finset.mem_filter.mpr ⟨hS,fun k => hF (he k)⟩
      exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hh) hX
    inter_sets := by
      intro E F hE hF δ hδ
      filter_upwards [hE (δ/2) (half_pos hδ),hF (δ/2) (half_pos hδ)] with X hX hY
      have hh : bad (E ∩ F) X ⊆ bad E X ∪ bad F X := by
        intro h hh
        obtain ⟨hS,hEF⟩ := hbad.mp hh
        by_cases k : (X,h) ∈ E
        · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hS,fun l => hEF ⟨k,l⟩⟩))
        · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hS,k⟩))
      have hc : ((bad (E ∩ F) X).card : ℝ) ≤ (bad E X).card + ((bad F X).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
      linarith }
  have : L.NeBot := by
    refine ⟨fun h => ?_⟩
    obtain ⟨δ,hδ,he⟩ := hS
    have hz : (∅ : Set (α × ℕ)) ∈ L := by simp [h]
    obtain ⟨X,hX,hY⟩ := (he.and (hz δ hδ)).exists
    exact (not_lt.mpr hX) (by simpa [bad] using hY)
  obtain ⟨V,hV⟩ := Ultrafilter.exists_le L
  refine ⟨V,Ultrafilter.eq_of_le ?_,hV ?_,?_⟩
  · intro E he
    apply hV (U := Prod.fst ⁻¹' E)
    intro δ hδ
    filter_upwards [hpos,he] with X hX hE
    simpa [bad,hE] using mul_pos hδ hX
  · intro δ hδ
    filter_upwards [hpos] with X hX
    have h : bad {z | z.2 ∈ S z.1} X = ∅ := by
      ext h
      simp [bad]
    rw [h,Finset.card_empty,Nat.cast_zero]
    exact mul_pos hδ hX
  · intro P hP
    by_contra! h
    have hn : ∀ᶠ z in (V : Filter (α × ℕ)), ¬P z.1 z.2 := by
      apply hV
      intro δ hδ
      simpa [bad] using (h δ hδ)
    exact (Ultrafilter.eventually_not.mp hn) hP
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

variable {α : Type*} {ι : Type} (G : E396Nil ι)
  {U : Ultrafilter α} {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.truncHom (d : ℕ) : G.Hom (G.truncate d) where
  raw := G.truncProj d
  cont := continuous_pi fun i => (G.truncProj_poly d i).continuous
  mul := G.trunc_mul d
  int := G.truncProj_int d

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.topFactor (hd : ∀ i, G.w i ≤ d) (f : C(G.Space,ℝ)) :
    ∃ F : C((G.truncate d).Space,ℝ),
      ∀ x, F ((G.truncHom d).map x) = G.avgTop d f x := by
  let B := fun x => G.avgTop d f (G.proj (G.truncSec d x))
  have hc : Continuous B := (G.avgTop d f).continuous.comp (G.continuous_proj.comp
    (continuous_pi fun i => (G.truncSec_poly d i).continuous))
  have he (x : ι → ℝ) : B (G.truncProj d x) = G.avgTop d f (G.proj x) :=
    G.avgTop_constant d hd _ (G.truncSec_proj x)
  have hr (x y) (h : (G.truncate d).rel x y) : B x = B y := by
    obtain ⟨z,hz,rfl⟩ := ((G.truncate d).rel_iff x y).mp h
    obtain ⟨a,rfl⟩ := G.trunc_proj_surj d x
    have hh := he (G.mul a (G.truncSec d z))
    rw [G.trunc_mul,G.truncProj_sec,G.proj_mul_int _ (G.truncSec_int hz)] at hh
    exact (he a).trans hh.symm
  let F : C((G.truncate d).Space,ℝ) :=
    ⟨Quotient.lift B hr,(G.truncate d).quotient_proj.continuous_iff.mpr hc⟩
  refine ⟨F,?_⟩
  intro x
  obtain ⟨a,rfl⟩ := G.proj_surjective x
  exact he a


variable {G}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.trunc (hnf : G.NoFlat U N g) (d : ℕ) :
    (G.truncate d).NoFlat U N (fun X t => G.truncProj d (g X t)) := by
  intro χ hχ hn P hP
  apply hnf _ (G.trunc_horiz hχ) _ P hP
  intro h
  apply hn
  ext x
  obtain ⟨a,rfl⟩ := G.trunc_proj_surj d x
  exact congrFun h a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.distributed_of_top (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    (hd : ∀ i, G.w i ≤ d) (ih : (G.truncate d).Ready U)
    (he : ∀ (a : ι → ℝ), (∀ i, G.w i < d → a i = 0) →
      ∀ f : C(G.Space,ℝ), G.empCLM U N g (G.slide a f) = G.empCLM U N g f) :
    G.Distributed U N g := by
  intro f
  obtain ⟨F,hF⟩ := G.topFactor hd f
  have hh : F.comp (G.truncHom d).map = G.avgTop d f := ContinuousMap.ext hF
  have hs : (G.truncate d).haar F = G.haar f := by
    rw [← G.haar_push (G.truncHom d).map _ F,hh,G.avgTop_haar]
    intro b
    obtain ⟨a,rfl⟩ := G.trunc_proj_surj d b
    exact ⟨a,(G.truncHom d).map_act a⟩
  have hL : G.empCLM U N g (G.avgTop d f) = G.empCLM U N g f := by
    apply G.haarList_preserve
    intro i hi t
    apply he
    intro j hj
    have hij := (G.topAxes_mem d i).mp hi
    have hji : j ≠ i := by rintro rfl;omega
    simp [e396_axis,hji]
  have hsub := ih N _ hN (fun X i => hg X i.val) (hnf.trunc d) F
  have hlim : G.empCLM U N g f = G.haar f := by
    rw [← hL,← hh,← hs]
    exact tendsto_nhds_unique (G.tendsto_emp U N g _) hsub
  rw [← hlim]
  exact G.tendsto_emp U N g f
end
end

                  
section
open Filter Finset Topology
open scoped BigOperators Classical
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_corr_diag (K : ℕ → ℕ → ℝ) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 ≤ K i i) (N : ℕ) :
    ∑ i ∈ range N, ∑ j ∈ range N, K i j ≤
     2 * ∑ h ∈ range N, ∑ j ∈ range (N-h), K (j+h) j := by
  have he : (∑ h ∈ range N, ∑ j ∈ range (N-h), K (j+h) j) =
      ∑ i ∈ range N, ∑ j ∈ range (i+1), K i j := by
    rw [← sum_range_diag_flip N (fun h j => K (j+h) j)]
    apply sum_congr rfl
    intro i _
    rw [← sum_range_reflect (fun j => K i j) (i+1)]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [Nat.sub_add_cancel (by omega : j ≤ i),Nat.add_sub_cancel]
  rw [he]
  clear he
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,sum_range_succ (fun i => ∑ j ∈ range (i+1), K i j)]
    simp_rw [sum_range_succ (n := N)]
    rw [sum_add_distrib]
    have heq : ∑ i ∈ range N, K i N = ∑ i ∈ range N, K N i := sum_congr rfl (fun i _ => hs i N)
    linarith [hp N]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_dense_corr (K : ℕ → ℕ → ℝ) {c M η : ℝ} {N : ℕ}
    (hs : ∀ i j, K i j = K j i) (hp : ∀ i, 0 ≤ K i i) (hb : ∀ i j, K i j ≤ M)
    (hN : 0 < N) (hM : 1 ≤ M) (hη : 0 < η) (he : 4 * M * η = c)
    (h : c * (N:ℝ)^2 ≤ ∑ i ∈ range N, ∑ j ∈ range N, K i j) :
    η * N ≤ ((range N).filter (fun h =>
      η * N ≤ ((N-h:ℕ):ℝ) ∧ η ≤ 𝔼 j ∈ range (N-h), K (j+h) j)).card := by
  let P := fun h : ℕ => η * N ≤ ((N-h:ℕ):ℝ) ∧ η ≤ 𝔼 j ∈ range (N-h), K (j+h) j
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hN' : 0 < (N:ℝ) := by positivity
  have hu : (∑ h ∈ range N, ∑ j ∈ range (N-h), K (j+h) j) ≤
      ∑ h ∈ range N, ((if P h then M * N else 0) + M * (η * N)) := by
    apply sum_le_sum
    intro k hk
    have hk' : 0 < ((N-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (mem_range.mp hk)
    have hlen : ((N-k:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
    have hb' : (∑ j ∈ range (N-k), K (j+k) j) ≤ M * ((N-k:ℕ):ℝ) := by
      simpa only [sum_const,card_range,nsmul_eq_mul,mul_comm M] using
        sum_le_sum (s := range (N-k)) (fun j _ => hb (j+k) j)
    by_cases h0 : P k
    · rw [ite_eq_left h0]
      exact hb'.trans ((mul_le_mul_of_nonneg_left hlen hM'.le).trans (le_add_of_nonneg_right
        (by positivity)))
    rw [ite_eq_right h0,zero_add]
    by_cases h1 : η * N ≤ ((N-k:ℕ):ℝ)
    · have h2 := lt_of_not_ge (show ¬ η ≤ 𝔼 j ∈ range (N-k), K (j+k) j from fun hh => h0 ⟨h1,hh⟩)
      rw [expect_eq_sum_div_card,card_range,div_lt_iff₀ hk'] at h2
      exact h2.le.trans ((mul_le_mul_of_nonneg_left hlen hη.le).trans (le_mul_of_one_le_left
        (by positivity) hM))
    · exact hb'.trans (mul_le_mul_of_nonneg_left (le_of_not_ge h1) hM'.le)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hu
  have htot := h.trans ((e396_corr_diag K hs hp N).trans (mul_le_mul_of_nonneg_left hu (by norm_num)))
  rw [← he] at htot
  change η * N ≤ (((range N).filter P).card:ℝ)
  apply le_of_mul_le_mul_left _ (show 0 < M * N by positivity)
  linarith


variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.corr (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    (hd : ∀ i, G.w i ≤ d) (ih : (G.truncate d).Ready U) (hf : ¬ G.Distributed U N g) :
    ∃ (a : ι → ℝ) (f : C(G.Space,ℝ)) (η : ℝ) (V : Ultrafilter (α × ℕ)),
      (∀ i, G.w i < d → a i = 0) ∧ 0 < η ∧ V.map Prod.fst = U ∧
      (∀ᶠ Xh in (V : Filter (α × ℕ)), let r := G.slide a f - f
        η * N Xh.1 ≤ ((N Xh.1-Xh.2:ℕ):ℝ) ∧
        η ≤ 𝔼 n ∈ range (N Xh.1-Xh.2), G.kernelZ hd r r
          (G.proj (g Xh.1 (n+Xh.2:ℕ))) (G.proj (g Xh.1 n))) ∧
      (∀ P : α → ℕ → Prop, (∀ᶠ Xh in (V : Filter (α × ℕ)), P Xh.1 Xh.2) →
        ∃ δ : ℝ, 0<δ ∧ ∀ᶠ X in (U : Filter α), δ * N X ≤ ((range (N X)).filter (P X)).card) := by
  have hh := mt (hnf.distributed_of_top hN hg hd ih) hf
  push Not at hh
  obtain ⟨a,ha,f,hf'⟩ := hh
  let r := G.slide a f - f
  have hn : G.empCLM U N g r ≠ 0 := by
    unfold r
    rw [map_sub]
    exact sub_ne_zero.mpr hf'
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (abs_pos.mpr hn)
  have he := ((G.tendsto_emp U N g r).abs.eventually (lt_mem_nhds hδ'))
  obtain ⟨c,hc,hc'⟩ := G.kernelZ_lower hd r hδ
  have := G.instCompact
  let M := max 1 (‖r‖*‖r‖)
  let η := c / (4 * M)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' := zero_lt_one.trans_le hM
  have hη : 0 < η := by unfold η; positivity
  let K := fun (X : α) (i j : ℕ) => G.kernelZ hd r r (G.proj (g X i)) (G.proj (g X j))
  let S := fun X => (range (N X)).filter (fun h => η * N X ≤ ((N X-h:ℕ):ℝ) ∧
      η ≤ 𝔼 j ∈ range (N X-h), K X (j+h) j)
  have hS : ∀ᶠ X in (U : Filter α), η * N X ≤ (S X).card := by
    filter_upwards [he,hN.eventually (eventually_gt_atTop 0)] with X hX hnX
    apply e396_dense_corr (K X) (c := c) (fun i j => G.kernelZ_symm hd r _ _)
      (fun i => G.kernelZ_diag hd r _) (fun i j => (G.kernelZ_bound hd r _ _).trans
        (le_max_right _ _)) hnX hM hη (mul_div_cancel₀ _ (by positivity))
    exact hc' _ _ hnX (le_of_lt hX)
  obtain ⟨V,hV,hVS,hVD⟩ := e396_dense_filter U N hN S ⟨η,hη,hS⟩
  refine ⟨a,f,η,V,ha,hη,hV,hVS.mono (fun _ hx => (mem_filter.mp hx).2),?_⟩
  intro P hP
  obtain ⟨δ',hδp,hδe⟩ := hVD P hP
  refine ⟨δ',hδp,?_⟩
  filter_upwards [hδe] with X hX
  exact hX.trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _))))
end
end

                 
section
open Filter Finset Topology
open scoped BigOperators Classical
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Distributed.uniform_upper (hdist : G.Distributed U N g)
    {β : Type*} [TopologicalSpace β] (W : C(β,C(G.Space,ℝ))) (hW : ∀ u, G.haar (W u) = 0)
    (u : α → β) {s : Set β} (hs : IsCompact s) (hu : ∀ X, u X ∈ s)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X in (U : Filter α), (𝔼 n ∈ range (N X), W (u X) (G.proj (g X n))) < η := by
  have hU : ∀ᶠ X in (U : Filter α), u X ∈ s := Eventually.of_forall hu
  obtain ⟨v,_,hv⟩ := hs.ultrafilter_le_nhds (U.map u) (le_principal_iff.mpr hU)
  have hl := hdist (W v)
  rw [hW v] at hl
  have := G.instCompact
  have ht : Tendsto (fun X => ‖W (u X) - W v‖) (U : Filter α) (𝓝 0) := by
    simpa using (((W.continuous.tendsto v).comp (show Tendsto u (U : Filter α) (𝓝 v)
      from hv)).sub_const (W v)).norm
  filter_upwards [((ht.add hl).eventually (gt_mem_nhds (show (0:ℝ)+0 < η by simpa)))] with X hX
  have hb := G.emp_bound N g (W (u X) - W v) X
  simp only [ContinuousMap.sub_apply,expect_sub_distrib,Real.norm_eq_abs] at hb
  exact lt_of_le_of_lt (sub_le_iff_le_add.mp ((le_abs_self _).trans hb)) hX

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.extend_len {M : α → ℕ} {Q : α → Polynomial ℝ} {η : ℝ}
    (hf : E396Flat U M Q) (hd : ∀ X, (Q X).natDegree ≤ d)
    (hη : 0 < η) (h : ∀ᶠ X in (U : Filter α), η * N X ≤ (M X:ℝ)) :
    E396Flat U N Q := by
  let A := max 1 η⁻¹
  have hA : 1 ≤ A := le_max_left _ _
  have hA' : 0 ≤ A := zero_le_one.trans hA
  apply hf.of_reparam (a := fun _ => 0) (b := 1) zero_lt_one hA hd (by simp)
  · filter_upwards with X
    simpa using mul_nonneg hA' (Nat.cast_nonneg (α := ℝ) (M X))
  · filter_upwards [h] with X hX
    exact (le_inv_mul_iff₀ hη).mpr hX |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_tendsto_corrLen {M : α → ℕ} {η : ℝ} (hN : Tendsto N (U : Filter α) atTop)
    (hη : 0 < η) (h : ∀ᶠ X in (U : Filter α), η * N X ≤ (M X:ℝ)) :
    Tendsto M (U : Filter α) atTop := by
  have h' : Tendsto (fun X => (M X : ℝ)) (U : Filter α) atTop :=
    tendsto_atTop_mono' _ h ((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hη)
  exact tendsto_atTop.2 fun k => (h'.eventually (eventually_ge_atTop (k:ℝ))).mono
    fun _ hx => Nat.cast_le.mp hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.pair_flat (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    (hd : ∀ i, G.w i ≤ d) (hd1 : 1 < d) (ih : (G.truncate d).Ready U)
    (ihp : ∀ V : Ultrafilter (α × ℕ), (G.pair d hd).Ready V) (hf : ¬ G.Distributed U N g) :
    ∃ (V : Ultrafilter (α × ℕ)) (χ : (G.PairIdx d → ℝ) → ℝ) (P : α × ℕ → Polynomial ℝ),
      V.map Prod.fst = U ∧
      (∀ R : α → ℕ → Prop, (∀ᶠ Xh in (V : Filter (α × ℕ)), R Xh.1 Xh.2) →
        ∃ δ : ℝ, 0<δ ∧ ∀ᶠ X in (U : Filter α), δ * N X ≤ ((range (N X)).filter (R X)).card) ∧
      (G.pair d hd).Horiz χ ∧ χ ≠ 0 ∧
      (∀ Xh t, (P Xh).eval t = χ (G.pairSample d (g Xh.1) Xh.2 t)) ∧
      E396Flat V (fun Xh => N Xh.1) P := by
  obtain ⟨a,f,η,V,ha,hη,hV,hC,hD⟩ := hnf.corr hN hg hd ih hf
  let r := G.slide a f - f
  let M := fun Xh : α × ℕ => N Xh.1 - Xh.2
  let L := fun Xh : α × ℕ => N Xh.1
  let p := fun Xh : α × ℕ => G.pairSample d (g Xh.1) Xh.2
  let u := fun Xh : α × ℕ => G.offFrac (g Xh.1) Xh.2
  have hM : ∀ᶠ Xh in (V : Filter (α × ℕ)), η * L Xh ≤ (M Xh:ℝ) :=
    hC.mono (fun _ hx => hx.1)
  have hL : Tendsto L (V : Filter (α × ℕ)) atTop := by
    have hu : Tendsto Prod.fst (V : Filter (α × ℕ)) (U : Filter α) := by
      rw [← hV]
      exact le_rfl
    exact hN.comp hu
  have hp : ∀ Xh, (G.pair d hd).Seq (p Xh) := fun Xh => (hg Xh.1).pairSample hd Xh.2
  have hnf' : ¬ (G.pair d hd).NoFlat V M p := by
    intro hn
    have hdist := ihp V _ _ (e396_tendsto_corrLen hL hη hM) hp hn
    have hs := hdist.uniform_upper (G.pairTest hd r r) (G.pairTest_haar hd hd1 ha f r)
      u isCompact_Icc (fun Xh => G.offFrac_mem (g Xh.1) Xh.2) hη
    obtain ⟨Xh,h₁,h₂⟩ := (hs.and hC).exists
    apply (not_lt.mpr h₂.2)
    simpa only [M,p,u,r,(hg Xh.1).pairTest,Nat.cast_add] using h₁
  unfold E396Nil.NoFlat at hnf'
  push Not at hnf'
  obtain ⟨χ,hχ,hχ',P,hP,hF⟩ := hnf'
  obtain ⟨b,Q,hQ,hQe⟩ := hχ.seq_poly hp
  have he : P = Q := funext fun Xh => Polynomial.funext fun t => (hP Xh t).trans (hQe Xh t).symm
  subst P
  exact ⟨V,χ,Q,hV,hD,hχ,hχ',hQe,hF.extend_len hQ hη hM⟩
end
end

             
section
open Finset Filter Topology
open scoped BigOperators
variable {ι : Type} [Fintype ι] {α : Type*} {U : Ultrafilter α}
    {N : α → ℕ} {x : α → ℕ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.hit (hx : E396TorWeyl U N x)
    (hN : Tendsto N (U : Filter α) atTop) (y : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in (U : Filter α), ∃ n ∈ range (N X),
      ∀ i, e396_wdist (x X n i - y i) < ε := by
  let F (z : UnitAddTorus ι) := max 0 (ε - ‖z-e396_wtorus y‖)
  have hc : Continuous F := by unfold F; fun_prop
  let f (z : ι → ℝ) := F (e396_wtorus z)
  have hf : Continuous f := hc.comp e396_wtorus_quotient.continuous
  have hp (z u : ι → ℝ) (hu : e396_intPoint u) : f (z+u) = f z := by
    refine congrArg F (funext fun i => ?_)
    obtain ⟨k,hk⟩ := hu i
    have hz : (u i : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨k,by simpa using hk⟩
    simp [e396_wtorus,hz]
  let V (v : ι → ℝ) := {z : UnitAddTorus ι | ε/2 < F (e396_wtorus v + z)}
  have ho (v : ι → ℝ) : IsOpen (V v) :=
    isOpen_lt continuous_const (hc.comp (f:=fun z => e396_wtorus v + z) (by fun_prop))
  have hs : Set.univ ⊆ ⋃ v, V v := by
    intro z _
    obtain ⟨v,hv⟩ := e396_wtorus_quotient.surjective (e396_wtorus y - z)
    refine Set.mem_iUnion.mpr ⟨v,?_⟩
    change ε/2 < F (e396_wtorus v + z)
    rw [hv,sub_add_cancel]
    simp only [F,sub_self,norm_zero,sub_zero,max_eq_right hε.le]
    linarith
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V ho hs
  have hh (u : ι → ℝ) : ε/2 ≤ ∑ v ∈ S, f (v+u) := by
    obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hS (Set.mem_univ (e396_wtorus u)))
    obtain ⟨hv,hv'⟩ := Set.mem_iUnion.mp hv
    have he : e396_wtorus (v+u) = e396_wtorus v + e396_wtorus u :=
      funext fun _ => AddCircle.coe_add _ _ _
    have hl : ε/2 ≤ f (v+u) := by unfold f; rw [he]; exact le_of_lt hv'
    exact hl.trans (single_le_sum (f:=fun v => f (v+u)) (fun _ _ => le_max_left _ _) hv)
  let A (v : ι → ℝ) (X : α) := 𝔼 n ∈ range (N X), (f (v+x X n) - f (x X n))
  have ht : Tendsto (fun X => ∑ v ∈ S, A v X) (U : Filter α) (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (f:=A) (a:=fun _ => 0) S
      (fun v _ => hx.invariant hf hp v)
  filter_upwards [ht.eventually_lt_const (half_pos hε),hN.eventually_ge_atTop 1] with X hX hn
  by_contra! hbad
  have hz (n : ℕ) (hn' : n ∈ range (N X)) : f (x X n) = 0 := by
    obtain ⟨i,hi⟩ := hbad n hn'
    have hle : ε ≤ ‖e396_wtorus (x X n) - e396_wtorus y‖ := by
      refine le_trans hi ?_
      unfold e396_wdist
      rw [AddCircle.coe_sub]
      exact norm_le_pi_norm (e396_wtorus (x X n) - e396_wtorus y) i
    exact max_eq_left (sub_nonpos.mpr hle)
  apply (not_le_of_gt hX)
  unfold A
  rw [← expect_sum_comm]
  apply le_trans (expect_const (s:=range (N X)) (nonempty_range_iff.mpr (by omega)) (ε/2)).ge
  apply expect_le_expect
  intro n hn'
  simp only [hz n hn', sub_zero]
  exact hh _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396TorWeyl.linear {γ : α → ι → ℝ} (hN : Tendsto N (U : Filter α) atTop)
    (hγ : ∀ k : ι → ℤ, k ≠ 0 → ¬ E396LinFlat U N (fun X => ∑ i, (k i:ℝ) * γ X i)) :
    E396TorWeyl U N (fun X n i => (n:ℝ)*γ X i) := by
  apply E396TorWeyl.of_poly hN
  intro k hk
  let θ (X : α) := ∑ i, (k i:ℝ) * γ X i
  refine ⟨1,fun t => Polynomial.C (θ t) * Polynomial.X,?_,Eventually.of_forall ?_⟩
  · intro h
    apply hγ k hk
    simpa [Polynomial.coeff_C_mul_X,θ] using h.linear
  intro X
  constructor
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
  intro n
  rw [Polynomial.eval_C_mul,Polynomial.eval_X]
  unfold θ
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396LinFlat.enlarge {M : α → ℕ} {θ : α → ℝ} (h : E396LinFlat U M θ)
    {D : ℕ} (hD : ∀ᶠ X in (U : Filter α), N X ≤ D*M X) : E396LinFlat U N θ := by
  obtain ⟨q,C,hq,hc,hw⟩ := h
  refine ⟨q,D*C,hq,by positivity,?_⟩
  filter_upwards [hw,hD] with X hx hd
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,?_⟩
  have he : (N X : ℝ) ≤ D*(M X:ℝ) := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wlinear_hit {γ : α → ι → ℝ} (hN : Tendsto N (U : Filter α) atTop)
    (hγ : ∀ k : ι → ℤ, k ≠ 0 → ¬ E396LinFlat U N (fun X => ∑ i, (k i:ℝ) * γ X i))
    {D : ℕ} (hD : 0 < D) (y : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X in (U : Filter α), ∃ n : ℕ, D*n ≤ N X ∧
      ∀ i, e396_wdist ((n:ℝ)*γ X i - y i) < ε := by
  let M := fun X => N X / D
  have hm : Tendsto M (U : Filter α) atTop := by
    refine tendsto_atTop.2 fun t => ?_
    filter_upwards [hN.eventually_ge_atTop (t*D)] with X hx
    exact (Nat.le_div_iff_mul_le hD).mpr hx
  have hb : ∀ᶠ X in (U : Filter α), N X ≤ (2*D)*M X := by
    filter_upwards [hm.eventually_ge_atTop 1] with X hx
    have ht : N X < D*(M X + 1) := Nat.lt_mul_div_succ _ hD
    rw [show 2*D*M X = D*(2*M X) by ring]
    exact ht.le.trans (Nat.mul_le_mul_left _ (by omega))
  have he := E396TorWeyl.linear (γ:=γ) hm (fun k hk h => hγ k hk (h.enlarge hb))
  filter_upwards [he.hit hm y hε] with X hx
  obtain ⟨n,hn,hi⟩ := hx
  exact ⟨n,(Nat.mul_le_mul_left D (mem_range.mp hn).le).trans (Nat.mul_div_le _ _),hi⟩
end

               
section
open Finset Filter Topology
open scoped BigOperators
variable {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdense_shift {N L : ℕ} (H : Finset ℕ) (hH : H ⊆ range N)
    (hL : 4*N < H.card*L) (hl : 0 < L) (m : ℕ) (hm : L*m ≤ N) :
    ∃ r : ℕ, 0 < r ∧ r ≤ L ∧ ∃ S ⊆ H, 2*N < S.card*(L*L) ∧ ∀ h ∈ S, h+r*m ∈ H := by
  let G (j : ℕ) := H.filter (fun h => h + (j+1)*m ∈ H)
  let A := (range L).biUnion G
  have hA : A ⊆ H := by
    intro x hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hj).1
  have hB : (H \ A).card * L ≤ 2*N := by
    by_contra! hbad
    obtain ⟨a,ha,b,hb,d,hd,hdl,he⟩ := e396_wdist_collision (H \ A)
      ((sdiff_subset).trans hH) hbad m hm
    apply (mem_sdiff.mp ha).2
    refine mem_biUnion.mpr ⟨d-1,mem_range.mpr (by omega),
      mem_filter.mpr ⟨(mem_sdiff.mp ha).1,?_⟩⟩
    rw [Nat.sub_add_cancel hd,he]
    exact (mem_sdiff.mp hb).1
  have hA' : 2*N < A.card*L := by
    have hc := card_sdiff_add_card H A
    rw [union_eq_left.mpr hA] at hc
    rw [← hc,Nat.add_mul] at hL
    omega
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range L) (fun j => (G j).card)
    (nonempty_range_iff.mpr hl.ne')
  have hk : A.card ≤ L * (G j).card := by
    have hu := sum_le_sum (s:=range L) (f:=fun r => (G r).card)
      (g:=fun _ => (G j).card) hmax
    exact card_biUnion_le.trans (by simpa using hu)
  refine ⟨j+1,Nat.succ_pos _,mem_range.mp hj,G j,filter_subset _ _,?_,
    fun h hh => (mem_filter.mp hh).2⟩
  exact hA'.trans_le ((Nat.mul_le_mul_right L hk).trans (le_of_eq (by ring)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdense_params {δ : ℝ} (hd : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ 4 < δ*L := by
  obtain ⟨L,hL⟩ := exists_nat_gt (4/δ)
  have hl : (0:ℝ) < L := lt_trans (by positivity) hL
  exact ⟨L,by exact_mod_cast hl,by rw [mul_comm];exact (div_lt_iff₀ hd).mp hL⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdense_count {δ : ℝ} {N L : ℕ} (hN : 0 < N) (hl : 4 < δ * L)
    {H : Finset ℕ} (hH : δ * N ≤ H.card) : 4*N < H.card*L := by
  have h1 : (0:ℝ) < N := by exact_mod_cast hN
  have h2 : 4 * (N:ℝ) < H.card * (L:ℝ) := by
    calc
      _ < δ * L * N := mul_lt_mul_of_pos_right hl h1
      _ = δ * N * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg _)
  exact_mod_cast h2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdense_cell [DecidableEq ι] {N : ℕ} (H : Finset ℕ) (hH : H ⊆ range N)
    (γ : ι → ℝ) :
    ∃ S ⊆ range N, S ⊆ H ∧ H.card ≤ Fintype.card (ι → Bool) * S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ i, |Int.fract ((a:ℝ)*γ i) - Int.fract ((b:ℝ)*γ i)| < 1 / 2 := by
  classical
  let f (h : ℕ) (i : ι) := decide (Int.fract ((h:ℝ)*γ i) < 1/2)
  let G (v : ι → Bool) := H.filter (fun h => f h = v)
  obtain ⟨v,hv,hmax⟩ := exists_max_image univ (fun v => (G v).card) univ_nonempty
  have hg : G v ⊆ H := filter_subset _ _
  refine ⟨G v,hg.trans hH,hg,?_,?_⟩
  · have hs := sum_le_sum (s:=univ) (f:=fun u => (G u).card) (g:=fun _ => (G v).card) hmax
    have ht : ∑ u, (G u).card = H.card := by
      unfold G
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    rw [ht,sum_const,card_univ,smul_eq_mul] at hs
    exact hs
  intro a ha b hb i
  have he := congrFun ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) i
  change decide (Int.fract ((a:ℝ)*γ i) < 1/2) = decide (Int.fract ((b:ℝ)*γ i) < 1/2) at he
  have hh : Int.fract ((a:ℝ)*γ i) < 1/2 ↔ Int.fract ((b:ℝ)*γ i) < 1/2 := by simpa using he
  rw [abs_lt]
  by_cases h : Int.fract ((a:ℝ)*γ i) < 1/2
  · have h' := hh.mp h
    constructor <;> linarith only [h,h',Int.fract_nonneg ((a:ℝ)*γ i),
      Int.fract_nonneg ((b:ℝ)*γ i)]
  have h' := mt hh.mpr h
  constructor <;> linarith only [h,h',Int.fract_lt_one ((a:ℝ)*γ i),
    Int.fract_lt_one ((b:ℝ)*γ i)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wcell (H : Finset ℕ) (γ : ι → ℝ) :=
  ∀ a ∈ H, ∀ b ∈ H, ∀ i, |Int.fract ((a:ℝ)*γ i) - Int.fract ((b:ℝ)*γ i)| < 1 / 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wfixedDiff (H : Finset ℕ) (F : ℕ → ℝ) :=
  ∀ s : ℕ, ∃ t : ℝ, ∀ n ∈ H, n+s ∈ H → F (n+s) - F n = t

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wfract_shift {x y : ℝ} (h : |Int.fract (x+y)-Int.fract x| < 1 / 2) :
    Int.fract (x+y) - Int.fract x = y - round y := by
  let z : ℤ := ⌊x+y⌋ - ⌊x⌋
  have he : Int.fract (x+y)-Int.fract x = y-(z:ℝ) := by
    unfold z Int.fract
    rw [Int.cast_sub]
    ring
  rw [he] at h ⊢
  have hr : round y = z := by
    apply round_eq_iff.mpr
    rw [abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  rw [hr]

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcell.shift {H : Finset ℕ} {γ : ι → ℝ} (hc : e396_wcell H γ)
    {s n : ℕ} (hn : n ∈ H) (hns : n+s ∈ H) (i : ι) :
    Int.fract (((n+s:ℕ):ℝ)*γ i) - Int.fract ((n:ℝ)*γ i) = s*γ i - round (s*γ i) := by
  have h := hc _ hns _ hn i
  rw [Nat.cast_add,add_mul] at h ⊢
  exact e396_wfract_shift h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcell.bracket {H : Finset ℕ} {γ : ι → ℝ} (hc : e396_wcell H γ)
    (c : ℝ) (B : ι → ℝ) :
    e396_wfixedDiff H (fun n => c + ∑ i, B i * Int.fract ((n:ℝ)*γ i)) := by
  intro s
  refine ⟨∑ i, B i * (s*γ i - round (s*γ i)),?_⟩
  intro n hn hns
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [← mul_sub,hc.shift hn hns i]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wfixedDiff.mul {H : Finset ℕ} {F : ℕ → ℝ} (h : e396_wfixedDiff H F)
    (a : ℝ) : e396_wfixedDiff H (fun n => a * F n) := by
  intro s
  obtain ⟨t,ht⟩ := h s
  exact ⟨a*t, fun n hn hns => by rw [← mul_sub,ht n hn hns]⟩
end

                
section
open Finset Filter Topology Polynomial
open scoped BigOperators

variable {N d L q : ℕ} {a B δ : ℝ} {H : Finset ℕ}
    {F : ℕ → ℝ} {P : ℝ[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wtaylor_degree (b : ℝ) (hd : P.natDegree ≤ d+1) :
    (P.taylor b - P).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_sub]
  rcases Nat.eq_or_lt_of_le (hd.trans hj) with h|h
  · rw [← h,coeff_taylor_natDegree,leadingCoeff,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt
    (by simpa only [natDegree_taylor] using h : (P.taylor b).natDegree < j),sub_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wtaylor_coeff (b : ℝ) (hd : P.natDegree ≤ d+1) :
    (P.taylor b - P).coeff d = (d+1:ℕ) * b * P.coeff (d+1) := by
  have hn : (hasseDeriv d P).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le P d) (by omega)
  rw [coeff_sub,taylor_coeff,eval_eq_sum_range' hn, sum_range_succ,sum_range_succ,
    sum_range_zero,hasseDeriv_coeff,hasseDeriv_coeff]
  simp only [zero_add,Nat.choose_self,Nat.cast_one,pow_zero,pow_one,one_mul,mul_one,
    (add_comm) 1 d,Nat.choose_succ_self_right]
  ring

                                                                              
                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wClose (N : ℕ) (H : Finset ℕ) (P : ℝ[X]) (F : ℕ → ℝ) (B : ℝ) :=
  ∀ n ∈ H, e396_wdist (P.eval (n:ℝ) + F n) * N ≤ B

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wClose.diff (hf : e396_wClose N H P F B) (hF : e396_wfixedDiff H F)
    (hd : P.natDegree ≤ d+1) (hs : 0 < d)
    {A : Finset ℕ} {s : ℕ} (ha : A ⊆ H) (hsa : ∀ n ∈ A, n+s ∈ H) :
    ∃ Q : ℝ[X], Q.natDegree ≤ d ∧ Q.coeff d = (d+1:ℕ)*s*P.coeff (d+1) ∧
      e396_wClose N A Q 0 (B+B) := by
  obtain ⟨t,ht⟩ := hF s
  refine ⟨(P.taylor (s:ℝ) - P) + C t,?_,?_,?_⟩
  · rw [natDegree_add_C]; exact e396_wtaylor_degree _ hd
  · rw [coeff_add,coeff_C_of_ne_zero hs.ne',add_zero,e396_wtaylor_coeff _ hd]
  intro n hn
  have he := e396_wdist_scaled_sub (Nat.cast_nonneg (α:=ℝ) N) (hf _ (hsa n hn)) (hf n (ha hn))
  rw [add_sub_add_comm,ht n (ha hn) (hsa n hn),Nat.cast_add] at he
  simpa only [Pi.zero_apply,add_zero,eval_add,eval_C,eval_sub,taylor_eval] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wClose.neglect (hf : e396_wClose N H P F B) (hH : H ⊆ range N)
    (hw : e396_wdist ((q:ℝ) * P.coeff d) * (N:ℝ)^(d+1) ≤ a) :
    e396_wClose N H (C (q:ℝ) * (P - C (P.coeff d) * X^d)) (fun n => q * F n) (q*B + a) := by
  intro n hn
  have he : e396_wdist (((n^d:ℕ):ℝ) * ((q:ℝ) * P.coeff d)) * N ≤ a := by
    refine le_trans (mul_le_mul_of_nonneg_right (e396_wdist_mul _ _) (Nat.cast_nonneg _)) ?_
    have hl : (n:ℝ)^d ≤ (N:ℝ)^d := by exact_mod_cast Nat.pow_le_pow_left (mem_range.mp (hH hn)).le d
    rw [Nat.cast_pow,mul_comm _ (e396_wdist _),mul_assoc]
    rw [pow_succ] at hw
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
      (e396_wdist_nonneg _)).trans hw
  have h := e396_wdist_scaled_sub (Nat.cast_nonneg (α:=ℝ) N)
    (e396_wdist_scaled q (Nat.cast_nonneg (α:=ℝ) N) (hf n hn)) he
  rw [eval_C_mul,eval_sub,eval_C_mul,eval_pow,eval_X]
  rw [Nat.cast_pow] at h
  convert h using 3
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wlower_degree (hd : P.natDegree ≤ d+1) :
    (C (q:ℝ) * (P - C (P.coeff (d+1)) * X^(d+1))).natDegree ≤ d := by
  refine natDegree_C_mul_le _ _ |>.trans ?_
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_sub, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [h,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n), sub_zero]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_divisor {r : ℕ} (hr : 0 < r) (hrL : r ≤ L) {x W : ℝ} (hW : 0 ≤ W)
    (hB : 0 ≤ B) (h : e396_wdist (r*x) * W ≤ B) :
    e396_wdist ((L.factorial:ℝ)*x) * W ≤ L.factorial*B := by
  obtain ⟨e,he⟩ := Nat.dvd_factorial hr hrL
  have he' : (e:ℝ) ≤ L.factorial := by
    exact_mod_cast (show e ≤ L.factorial by rw [he]; exact Nat.le_mul_of_pos_left e hr)
  have hc := (e396_wdist_scaled e hW h).trans (mul_le_mul_of_nonneg_right he' hB)
  rwa [← mul_assoc,mul_comm (e:ℝ), ← Nat.cast_mul,← he] at hc

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_widen {x W : ℝ} (hL : 0 < L) (hn : 2*L ≤ N)
    (hW : 0 < W) (hs : 4*B ≤ W)
    (h : ∀ m : ℕ, L*m ≤ N → e396_wdist (m*x) * W ≤ B) :
    e396_wdist x * (W * N) ≤ 2*L*B := by
  let M := N/L
  have hm : 0 < M := Nat.div_pos (by omega) hL
  have he : B/W ≤ 1/4 := by rw [div_le_iff₀ hW]; linarith
  have hh (m : ℕ) (hm' : m ≤ M) :
      e396_wdist ((m:ℝ)*x) ≤ B/W :=
    (le_div_iff₀ hW).mpr (h m ((Nat.mul_le_mul_left L hm').trans (Nat.mul_div_le N L)))
  have ht := (le_div_iff₀ hW).mp (e396_wdist_multiples _ _ _ hm he hh)
  have hb : (N:ℝ) ≤ 2 * L * M := by
    have := Nat.lt_mul_div_succ N hL
    change N < L * (M+1) at this
    exact_mod_cast (show N ≤ 2 * L * M by
      rw [show 2*L*M = L*(2*M) by ring]
      exact this.le.trans (Nat.mul_le_mul_left _ (by omega)))
  calc
    _ ≤ e396_wdist x * (W * (2 * L * M)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hW.le) (e396_wdist_nonneg _)
    _ = 2 * L * (M * e396_wdist x * W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
end

                  
section
open Finset Filter Topology Polynomial
open scoped BigOperators

variable {N d L q : ℕ} {a B δ : ℝ} {H : Finset ℕ}
    {F : ℕ → ℝ} {P : ℝ[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wNear (d : ℕ) : Prop :=
  ∀ B δ : ℝ, 0 ≤ B → 0 < δ → ∃ (q : ℕ) (b : ℝ), 0 < q ∧ 0 ≤ b ∧
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℝ[X]) (F : ℕ → ℝ) (H : Finset ℕ),
      P.natDegree ≤ d → H ⊆ range N → δ*N ≤ H.card →
      e396_wClose N H P F B → e396_wfixedDiff H F →
      ∀ j, 1 ≤ j → (2 ≤ j ∨ F = 0) → e396_wdist (q * P.coeff j) * (N:ℝ)^(j+1) ≤ b

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wnear_zero : e396_wNear 0 := by
  intro B δ _ _
  refine ⟨1,0,by norm_num,le_rfl,Eventually.of_forall ?_⟩
  intro N P F H hd _ _ _ _ j hj _
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),mul_zero,e396_wdist_zero,
    zero_mul]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wnear_one : e396_wNear 1 := by
  intro B δ hB hδ
  obtain ⟨L,hL,hld⟩ := e396_wdense_params hδ
  obtain ⟨M,hM⟩ := exists_nat_gt (8 * L.factorial * B)
  refine ⟨L.factorial,4*L*L.factorial*B,Nat.factorial_pos _,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*L), eventually_ge_atTop M] with N hn hn'
  intro P F H hd hH hc hw _ j hj hj'
  by_cases h : j=1
  · subst j
    have hz : F=0 := hj'.resolve_left (by omega)
    subst F
    have he : 8 * L.factorial * B ≤ N := hM.le.trans (by exact_mod_cast hn')
    have hpos : 0 < N := by omega
    have hh := e396_wdense_count hpos hld hc
    rw [pow_succ,pow_one]
    refine e396_wdist_many H hH (by omega) hL hn _ (-P.coeff 0) _ _ (by positivity) hB he ?_
    intro n h
    have ht := hw n h
    rw [eval_eq_sum_range' (show P.natDegree<2 by omega),sum_range_succ,sum_range_succ,
      sum_range_zero] at ht
    simpa only [zero_add,pow_zero,pow_one,mul_one,Pi.zero_apply,add_zero,sub_neg_eq_add,
        (add_comm) (P.coeff 0),mul_comm (P.coeff 1)] using ht
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),mul_zero,e396_wdist_zero,
    zero_mul]
  positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wnear_leading (h : e396_wNear d) (hd : 0 < d)
    (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ (q : ℕ) (b : ℝ), 0 < q ∧ 0 ≤ b ∧
      ∀ᶠ N : ℕ in atTop, ∀ (P : ℝ[X]) (F : ℕ → ℝ) (H : Finset ℕ),
        P.natDegree ≤ d+1 → H ⊆ range N → δ*N ≤ H.card →
        e396_wClose N H P F B → e396_wfixedDiff H F →
        e396_wdist (q * P.coeff (d+1)) * (N:ℝ)^(d+1+1) ≤ b := by
  obtain ⟨L,hL,hld⟩ := e396_wdense_params hδ
  obtain ⟨q,b,hq,hb,hh⟩ := h (B+B) (1/((L:ℝ)*L)) (by positivity) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (4*(L.factorial*b))
  refine ⟨L.factorial*(q*(d+1)),2*L*(L.factorial*b),by positivity,by positivity,?_⟩
  filter_upwards [hh,eventually_ge_atTop (2*L), eventually_ge_atTop M] with N hn hn' hn''
  intro P F H hx hH hc hw hf
  have hpos : 0 < N := by omega
  have he : 4*(L.factorial*b) ≤ (N:ℝ)^(d+1) := by
    refine hM.le.trans (le_trans (show (M:ℝ) ≤ N by exact_mod_cast hn'') ?_)
    exact le_self_pow₀ (by exact_mod_cast hpos) (Nat.succ_ne_zero d)
  rw [pow_succ]
  refine e396_wdist_widen hL hn' (by positivity) he ?_
  intro m hm
  obtain ⟨r,hr,hrL,S,hS,hcard,hshift⟩ :=
    e396_wdense_shift H hH (e396_wdense_count hpos hld hc) hL m hm
  obtain ⟨Q,hQ,hcQ,hwQ⟩ := hw.diff hf hx hd hS hshift
  have hS' : 1/((L:ℝ)*L)*N ≤ S.card := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    exact_mod_cast (show N ≤ S.card*(L*L) by omega)
  have he' := hn Q 0 S hQ (hS.trans hH) hS' hwQ
    (fun s => ⟨0,fun _ _ _ => sub_self _⟩) d hd (Or.inr rfl)
  rw [hcQ,Nat.cast_mul] at he'
  rw [Nat.cast_mul,Nat.cast_mul]
  have h₁ := e396_wdist_divisor (x:=(q:ℝ)*((d+1:ℕ):ℝ)*m*P.coeff (d+1)) hr hrL
    (show 0 ≤ (N:ℝ)^(d+1) by positivity) hb
  convert h₁ (by convert he' using 3; ring) using 3
  ring



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wnear (d : ℕ) : e396_wNear d := by
  induction d with
  | zero => exact e396_wnear_zero
  | succ d ih =>
    by_cases hd : d=0
    · subst d; exact e396_wnear_one
    intro B δ hB hδ
    obtain ⟨q,b,hq,hb,hl⟩ := e396_wnear_leading ih (Nat.pos_of_ne_zero hd) hB hδ
    obtain ⟨q',b',hq',hb',hl'⟩ := ih (q*B+b) δ (by positivity) hδ
    refine ⟨q'*q,max b' (q'*b),by positivity,hb'.trans (le_max_left _ _),?_⟩
    filter_upwards [hl,hl'] with N h h'
    intro P F H hx hH hc hw hf j hj hj'
    have h₀ := h P F H hx hH hc hw hf
    by_cases he : j=d+1
    · subst j
      rw [Nat.cast_mul,mul_assoc]
      exact (e396_wdist_scaled q' (by positivity) h₀).trans (le_max_right _ _)
    have h₁ := h' _ _ H (e396_wlower_degree (q:=q) hx) hH hc (hw.neglect hH h₀) (hf.mul q)
      j hj (hj'.imp_right fun h => by funext n; simp [h])
    rw [coeff_C_mul,coeff_sub,coeff_C_mul_X_pow,ite_eq_right he,sub_zero,
      ← mul_assoc,← Nat.cast_mul] at h₁
    exact h₁.trans (le_max_left _ _)
end

               
section
open Finset Filter Topology Polynomial
open scoped BigOperators

variable {ι : Type} [Fintype ι]
    {N d L q : ℕ} {a B b δ : ℝ} {H : Finset ℕ}
    {F : ℕ → ℝ} {P : ℝ[X]} {A γ : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wClose.linear (h : e396_wClose N H P F B) (hH : H ⊆ range N)
    (hd : P.natDegree ≤ d)
    (hcoeff : ∀ j, 2 ≤ j → e396_wdist (q * P.coeff j) * (N:ℝ)^(j+1) ≤ b)
    {n : ℕ} (hn : n ∈ H) :
    e396_wdist ((q:ℝ)*(P.coeff 0 + P.coeff 1 * n + F n)) * N ≤ q*B + d*b := by
  let T (j : ℕ) := P.coeff (j+1+1) * (n:ℝ)^(j+1+1)
  have he : P.eval (n:ℝ) = (∑ j ∈ range d, T j) + P.coeff 1 * n + P.coeff 0 := by
    rw [eval_eq_sum_range' (show P.natDegree < d+1+1 by omega),sum_range_succ',sum_range_succ']
    simp only [T,zero_add,pow_zero,pow_one,mul_one]
  have hw (j : ℕ) (_ : j ∈ range d) : e396_wdist ((q:ℝ) * T j) * N ≤ b := by
    let a := j+1+1
    have hu := hcoeff a (by unfold a; omega)
    rw [pow_succ] at hu
    have h₁ : ((n^a:ℕ):ℝ)*N ≤ (N:ℝ)^a*N := by
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (mem_range.mp (hH hn)).le _)
    have h₂ : (q:ℝ)*T j = ((n^a:ℕ):ℝ)*(q*P.coeff a) := by
      unfold T a
      push_cast; ring
    rw [h₂]
    calc
      _ ≤ ((n^a:ℕ):ℝ)*e396_wdist (q*P.coeff a)*N :=
        mul_le_mul_of_nonneg_right (e396_wdist_mul _ _) (Nat.cast_nonneg _)
      _ = e396_wdist (q*P.coeff a)*(((n^a:ℕ):ℝ)*N) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (e396_wdist_nonneg _)).trans hu
  have ht := e396_wdist_scaled_sum _ _ (Nat.cast_nonneg (α:=ℝ) N) hw
  rw [card_range,← mul_sum] at ht
  have hr := e396_wdist_scaled_sub (Nat.cast_nonneg (α:=ℝ) N)
    (e396_wdist_scaled q (Nat.cast_nonneg (α:=ℝ) N) (h n hn)) ht
  rw [he] at hr
  convert hr using 3
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wρ (x : ℝ) : ℝ := x - round x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wρ_sub (z : ℤ) (x : ℝ) (h : |x - z| < 1 / 2) :
    e396_wρ x = x - z := by
  have hr : round x = z := by
    apply round_eq_iff.mpr
    rw [abs_lt] at h
    exact ⟨by linarith, by linarith⟩
  rw [e396_wρ,hr]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wρ_mul (m : ℕ) (x : ℝ) (h : (m:ℝ)*e396_wdist x < 1 / 2) :
    e396_wρ (m*x) = m * e396_wρ x := by
  have he : (m:ℝ)*x - ((m * round x:ℤ):ℝ) = m * e396_wρ x := by
    unfold e396_wρ; push_cast; ring
  refine (e396_wρ_sub _ _ ?_).trans he
  rw [he,abs_mul,Nat.abs_cast]
  rwa [e396_wdist_eq] at h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wρphase (A γ : ι → ℝ) (a : ℝ) (s : ℕ) :=
  a*s + ∑ i, A i * e396_wρ (s*γ i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wρphase.mul {s t : ℕ} (ht : t ≤ L)
    (hh : ∀ i, (L:ℝ)*e396_wdist (s*γ i) < 1 / 2) :
    e396_wρphase A γ a (t*s) = t * e396_wρphase A γ a s := by
  unfold e396_wρphase
  rw [Nat.cast_mul,mul_add,mul_sum]
  congr 1
  · ring
  refine sum_congr rfl fun i _ => ?_
  have hi := lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by exact_mod_cast ht : (t:ℝ) ≤ L) (e396_wdist_nonneg _)) (hh i)
  rw [mul_assoc (t:ℝ),e396_wρ_mul _ _ hi,mul_left_comm]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcell.rigid (h : e396_wcell H γ) (hH : H ⊆ range N)
    (hL : 2*N < H.card*L) (hB : 0 ≤ B)
    {c : ℝ} (hf : ∀ n ∈ H,
      e396_wdist ((q:ℝ)*(b + a*n + (c + ∑ i, A i * Int.fract ((n:ℝ)*γ i)))) * N ≤ B)
    {s : ℕ} (hs : L*s ≤ N)
    (he : ∀ i, (L:ℝ)*e396_wdist (s*γ i) < 1 / 2) :
    e396_wdist ((L.factorial:ℝ)*q * e396_wρphase A γ a s)*N ≤ L.factorial*(B+B) := by
  obtain ⟨n,hn,m,hm,r,hr,hrL,hne⟩ := e396_wdist_collision H hH hL s hs
  subst m
  have hc := e396_wdist_scaled_sub (Nat.cast_nonneg (α:=ℝ) N) (hf _ hm) (hf _ hn)
  have heq : (b + a*↑(n+r*s) + (c + ∑ i, A i * Int.fract (((n+r*s:ℕ):ℝ)*γ i))) -
      (b + a*n + (c + ∑ i, A i * Int.fract ((n:ℝ)*γ i))) = e396_wρphase A γ a (r*s) := by
    rw [add_sub_add_comm,add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,
      ← sum_sub_distrib,e396_wρphase]
    congr 1
    · push_cast; ring
    exact sum_congr rfl fun i _ => by rw [← mul_sub,h.shift hn hm i]; rfl
  rw [← mul_sub,heq,e396_wρphase.mul hrL he,mul_left_comm] at hc
  rw [mul_assoc]
  exact e396_wdist_divisor hr hrL (Nat.cast_nonneg _) (by positivity) hc
end

                
section
open Finset Filter Topology Polynomial
open scoped BigOperators

variable {ι : Type} [Fintype ι] {N J L q : ℕ} {a B : ℝ} {A γ : ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wρ_tower (hL : 0 < L) (hJ : J = 4*L) {b : ℤ} (hb : |b| ≤ 1) {x : ℝ}
    (h : e396_wdist (x - b/(J:ℝ)) < 1 / ((J:ℝ)*J)) :
    (L:ℝ)*e396_wdist x < 1/2 ∧ L*e396_wdist (J*x) < 1/2 ∧
      J*e396_wρ x - e396_wρ (J*x) = b := by
  have hj : (J:ℝ) = 4 * L := by exact_mod_cast hJ
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have hpos : (0:ℝ) < J := by linarith
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  let z := round (x-b/(J:ℝ))
  have he : |x - b/(J:ℝ) - z| < 1 / ((J:ℝ)*J) := by rwa [e396_wdist_eq] at h
  have ht : (J:ℝ) * |x - (z:ℝ)| < 2 := by
    have h₁ : |x-b/(J:ℝ)-z| < 1/(J:ℝ) :=
      he.trans_le (one_div_le_one_div_of_le hpos (le_mul_of_one_le_right hpos.le hj'))
    have h₂ : |(b:ℝ)/(J:ℝ)| ≤ 1/(J:ℝ) := by
      rw [abs_div,abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hb) hpos.le
    have h₃ := abs_add_le (x-b/(J:ℝ)-z) (b/(J:ℝ))
    rw [sub_right_comm, sub_add_cancel] at h₃
    rw [sub_right_comm] at h₁
    rw [mul_comm,← lt_div_iff₀ hpos]
    linarith only [h₁,h₂,h₃,show (2:ℝ)/J = 1/J+1/J by ring]
  let w := (J:ℤ)*z + b
  have hu : (J:ℝ) * |(J:ℝ)*x - w| < 1 := by
    have hw : (J:ℝ)*x - w = J * (x-b/(J:ℝ)-z) := by
      unfold w; push_cast; field_simp; ring
    rw [hw,abs_mul,abs_of_pos hpos,← mul_assoc,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp he
  have hu₁ : |x - z| < 1/2 := by
    have hh := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ J by linarith) (abs_nonneg (x-z))
    linarith
  have hu₂ : |J*x - w| < 1/2 := by
    have hh := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ J by linarith) (abs_nonneg (J*x-w))
    linarith
  rw [e396_wdist_eq,e396_wdist_eq]
  change L * |e396_wρ x| < (1:ℝ)/2 ∧ L * |e396_wρ (J*x)| < (1:ℝ)/2 ∧ _
  rw [e396_wρ_sub z x hu₁,e396_wρ_sub w (J*x) hu₂]
  rw [hj] at ht
  rw [hj] at hu
  constructor
  · linarith only [ht]
  constructor
  · rw [hj]
    linarith only [hu]
  · unfold w; push_cast; ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wρphase.carry (hL : 0 < L) (hJ : J = 4*L)
    (h : ∀ s : ℕ, L*s ≤ N → (∀ i, (L:ℝ)*e396_wdist (s*γ i) < 1 / 2) →
      e396_wdist ((q:ℝ)*e396_wρphase A γ a s)*N ≤ B)
    {Y : ι → ℤ} (hY : ∀ i, |Y i| ≤ 1) {s : ℕ} (hs : L*J*s ≤ N)
    (he : ∀ i, e396_wdist (s*γ i - Y i/(J:ℝ)) < 1 / ((J:ℝ)*J)) :
    e396_wdist ((q:ℝ) * (∑ i, A i * Y i)) * N ≤ J*B + B := by
  have ht (i : ι) := e396_wρ_tower hL hJ (hY i) (he i)
  have hs' : L*(J*s) ≤ N := by rwa [← mul_assoc]
  have hs₁ := h s ((Nat.mul_le_mul_left L (Nat.le_mul_of_pos_left s (by omega : 0 < J))).trans hs')
    (fun i => (ht i).1)
  have hs₂ := h (J*s) hs' (fun i => by rw [Nat.cast_mul,mul_assoc]; exact (ht i).2.1)
  have hp := e396_wdist_scaled_sub (Nat.cast_nonneg (α:=ℝ) N)
    (e396_wdist_scaled J (Nat.cast_nonneg (α:=ℝ) N) hs₁) hs₂
  have eq : J*e396_wρphase A γ a s - e396_wρphase A γ a (J*s) = ∑ i, A i * Y i := by
    unfold e396_wρphase
    rw [Nat.cast_mul,mul_add,mul_sum,add_sub_add_comm,show J*(a*s)-a*(J*s)=0 by ring,
      zero_add,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (J:ℝ), ← mul_sub,mul_assoc (J:ℝ) _ (γ i),(ht i).2.2]
  rw [mul_left_comm (J:ℝ),← mul_sub,eq] at hp
  exact hp
end

                  
section
open Finset Filter Topology Polynomial
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] {d : ℕ} {a B δ : ℝ} {α : Type*}
    {U : Ultrafilter α} {N : α → ℕ} {γ A : α → ι → ℝ} {c : α → ℝ}
    {P : α → ℝ[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcell_linear (hN : Tendsto N (U : Filter α) atTop)
    (hd : ∀ X, (P X).natDegree ≤ d) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hc : ∀ᶠ X in (U : Filter α), ∃ H ⊆ range (N X), δ*N X ≤ H.card ∧
      e396_wClose (N X) H (P X)
        (fun n => c X + ∑ i, A X i * Int.fract ((n:ℝ)*γ X i)) B) :
    ∃ (q L : ℕ) (b : ℝ), 0 < q ∧ 0 < L ∧ 0 ≤ b ∧
      ∀ᶠ X in (U : Filter α), ∀ s : ℕ, L*s ≤ N X →
        (∀ i, (L:ℝ) * e396_wdist (s * γ X i) < 1 / 2) →
          e396_wdist (q * e396_wρphase (A X) (γ X) ((P X).coeff 1) s)*N X ≤ b := by
  let R := Fintype.card (ι → Bool)
  have hR : 0 < R := Fintype.card_pos
  let η := δ/R
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨L,hL,hld⟩ := e396_wdense_params hη
  obtain ⟨q,b,hq,hb,hl⟩ := e396_wnear d B η hB hη
  refine ⟨L.factorial*q,L,L.factorial*(q*B+d*b+(q*B+d*b)),
    by positivity,hL,by positivity,?_⟩
  filter_upwards [hc,hN.eventually hl,hN.eventually_gt_atTop 0] with X he hs hn
  obtain ⟨H,hH,hh,hc⟩ := he
  obtain ⟨S,hS,hsub,hcard,hcell⟩ := e396_wdense_cell H hH (γ X)
  have hηS : η*N X ≤ S.card := by
    unfold η
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (S.card:ℝ)]
    apply hh.trans
    exact_mod_cast hcard
  have hc' : e396_wClose (N X) S (P X)
      (fun n => c X + ∑ i, A X i * Int.fract ((n:ℝ)*γ X i)) B :=
    fun n hn => hc n (hsub hn)
  have h₁ := hs (P X) _ S (hd X) hS hηS hc' (e396_wcell.bracket hcell _ _)
  have h₂ := e396_wdense_count hn hld hηS
  have h₃ (j) (hj : 2 ≤ j) := h₁ j (by omega) (Or.inl hj)
  intro s ha ht
  rw [Nat.cast_mul]
  exact e396_wcell.rigid hcell hS (by omega) (by positivity)
    (fun n hn => hc'.linear hS (hd X) h₃ hn) ha ht



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcell_flat (hN : Tendsto N (U : Filter α) atTop)
    (hd : ∀ X, (P X).natDegree ≤ d)
    (hγ : ∀ k : ι → ℤ, k ≠ 0 → ¬ E396LinFlat U N (fun X => ∑ i, (k i:ℝ) * γ X i))
    (hB : 0 ≤ B) (hδ : 0 < δ)
    (hc : ∀ᶠ X in (U : Filter α), ∃ H ⊆ range (N X), δ*N X ≤ H.card ∧
      e396_wClose (N X) H (P X)
        (fun n => c X + ∑ i, A X i * Int.fract ((n:ℝ)*γ X i)) B) :
    ∀ i, E396LinFlat U N (fun X => A X i) := by
  obtain ⟨q,L,b,hq,hL,hb,hl⟩ := e396_wcell_linear hN hd hB hδ hc
  intro i
  let J := 4*L
  let Y : ι → ℤ := fun j => if j=i then 1 else 0
  have hJ : 0 < J := by unfold J; positivity
  have hY (j : ι) : |Y j| ≤ 1 := by unfold Y; split <;> simp
  have ht := e396_wlinear_hit hN hγ (D:=L*J) (Nat.mul_pos hL hJ)
    (fun j => (Y j:ℝ)/J) (ε:=1/((J:ℝ)*J)) (by positivity)
  refine ⟨q,J*b+b,hq,by positivity,?_⟩
  filter_upwards [ht,hl] with X he hs
  obtain ⟨s,hs',he⟩ := he
  have hc' := e396_wρphase.carry hL (J:=J) rfl hs hY hs' he
  rw [show ∑ j,A X j * (Y j:ℝ) = A X i by simp [Y],e396_wdist_eq] at hc'
  exact ⟨_,hc'⟩



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcell_pure (hN : Tendsto N (U : Filter α) atTop)
    (hd : ∀ X, (P X).natDegree ≤ d) (hB : 0 ≤ B) (hδ : 0 < δ)
    (hc : ∀ᶠ X in (U : Filter α), ∃ H ⊆ range (N X), δ*N X ≤ H.card ∧
      e396_wClose (N X) H (P X) 0 B) :
    E396ExtraFlat U N P := by
  obtain ⟨q,b,hq,hb,hl⟩ := e396_wnear d B δ hB hδ
  refine ⟨q,b,hq,hb,?_⟩
  filter_upwards [hN.eventually hl,hc] with X hi he
  obtain ⟨H,hH,hc,h⟩ := he
  intro j hj
  have ht := hi _ _ H (hd X) hH hc h (fun s => ⟨0,fun _ _ _ => sub_self _⟩)
    j hj (Or.inr rfl)
  rw [e396_wdist_eq] at ht
  exact ⟨_,ht⟩
end

                  
section
open Finset Filter Topology Polynomial
open scoped BigOperators Classical

                                                                               
                                                                             
                                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_recovery {ι : Type} [Fintype ι] {α : Type*} (U : Ultrafilter α)
    {N : α → ℕ} {γ A : α → ι → ℝ} {c : α → ℝ} {T : α → ℝ[X]} {d : ℕ}
    (hN : Tendsto N (U : Filter α) atTop) (hd : ∀ X, (T X).natDegree ≤ d)
    (hγ : ∀ k : ι → ℤ, k ≠ 0 → ¬ E396LinFlat U N (fun X => ∑ i, (k i:ℝ) * γ X i))
    (hh : ∃ (q : ℕ) (C δ : ℝ), 0 < q ∧ 0 ≤ C ∧ 0 < δ ∧
      ∀ᶠ X in (U : Filter α), δ * N X ≤ ((range (N X)).filter (fun h : ℕ => ∃ z : ℤ,
        |(q:ℝ)*(c X+(T X).eval (h:ℝ)+∑ i,A X i*Int.fract ((h:ℝ)*γ X i))-z| * N X ≤ C)).card) :
    (∀ i, E396LinFlat U N (fun X => A X i)) ∧
    ((∀ᶠ X in (U : Filter α), ∀ i, A X i = 0) → E396ExtraFlat U N T) := by
  obtain ⟨q,B,δ,hq,hB,hδ,h⟩ := hh
  let P (x : α) := C (q:ℝ) * T x + C (q*c x)
  have hp (x : α) : (P x).natDegree ≤ d := by
    unfold P
    rw [natDegree_add_C]
    exact (natDegree_C_mul_le _ _).trans (hd x)
  let A' (x : α) (i : ι) := (q:ℝ)*A x i
  have hc : ∀ᶠ X in (U : Filter α), ∃ H ⊆ range (N X), δ*N X ≤ H.card ∧
      e396_wClose (N X) H (P X)
        (fun n => (0:ℝ) + ∑ i, A' X i * Int.fract ((n:ℝ)*γ X i)) B := by
    filter_upwards [h] with x hx
    refine ⟨_,filter_subset _ _,hx,?_⟩
    intro n hn
    obtain ⟨z,hz⟩ := (mem_filter.mp hn).2
    have he : (P x).eval (n:ℝ) + (0 + ∑ i,A' x i * Int.fract ((n:ℝ)*γ x i)) =
        (q:ℝ)*(c x+(T x).eval (n:ℝ)+∑ i,A x i*Int.fract ((n:ℝ)*γ x i)) := by
      simp only [P,A',eval_add,eval_C_mul,eval_C,mul_assoc,← mul_sum]
      ring
    rw [he,e396_wdist_eq]
    exact (mul_le_mul_of_nonneg_right (round_le _ z) (Nat.cast_nonneg _)).trans hz
  constructor
  · intro i
    obtain ⟨m,b,hm,hb,hf⟩ := e396_wcell_flat hN hp hγ hB hδ hc i
    refine ⟨m*q,b,Nat.mul_pos hm hq,hb,?_⟩
    simpa only [A',Nat.cast_mul,mul_assoc] using hf
  intro hzero
  have he : ∀ᶠ X in (U : Filter α), ∃ H ⊆ range (N X), δ*N X ≤ H.card ∧
      e396_wClose (N X) H (P X) 0 B := by
    filter_upwards [hc,hzero] with x hh hz
    obtain ⟨H,hH,hh,hc⟩ := hh
    refine ⟨H,hH,hh,?_⟩
    intro n hn
    simpa only [A',hz,mul_zero,zero_mul,sum_const_zero,add_zero,Pi.zero_apply] using hc n hn
  obtain ⟨m,b,hm,hb,hf⟩ := e396_wcell_pure hN hp hB hδ he
  refine ⟨m*q,b,Nat.mul_pos hm hq,hb,?_⟩
  filter_upwards [hf] with x hx
  intro j hj
  simpa only [P,coeff_add,coeff_C_of_ne_zero (show j≠0 by omega),coeff_C_mul,add_zero,
    Nat.cast_mul,mul_assoc] using hx j hj
end

                  
section
open Filter Finset Topology Polynomial
open scoped BigOperators Classical
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] [DecidableEq ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}
  {hd : ∀ i, G.w i ≤ d} {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pair_coeff (hη : (G.pair d hd).Horiz η) {p : ℝ → ι → ℝ}
    (hp : G.Seq p) {h : ℝ} {P R S : ℝ[X]}
    (hP : ∀ t, P.eval t = η (G.pairSample d p h t))
    (hR : ∀ t, R.eval t = η (G.pairProj d (p t) (p t)))
    (hS : ∀ t, S.eval t = G.pairChar η (p (t+h)) (G.mul (p t) (G.offset p h))) :
    P.coeff 1 = R.coeff 1 + S.coeff 1 +
      ∑ i, G.skewSlope η p i * Int.fract (h * G.slope p i) := by
  let B := fun i : G.FirstIdx => G.pairSkew η (p 0) (G.firstSec (Pi.single i 1))
  let D := G.pairChar η (G.offset p h) (G.mul (G.offFrac p h) (G.offInt p h))
  have he : P = R + S + (∑ i, (C (B i) + C (G.skewSlope η p i) * X) *
      C (Int.fract (h * G.slope p i))) + C D := by
    apply Polynomial.funext
    intro t
    rw [hP,E396Nil.pairSample,hη.pair_split (hp.offset_agree t h) (G.offset_agree p h)]
    simp only [eval_add,eval_finsetSum,eval_mul,eval_C,eval_X,hR,hS]
    congr 2
    rw [hη.pairSkew_sum]
    apply sum_congr rfl
    intro i _
    have hi : G.offFrac p h i = Int.fract (h * G.slope p i) :=
      congrFun (G.firstProj_sec (fun j => Int.fract (h * G.slope p j))) i
    rw [hi,hη.skew_affine hp]
    rfl
  rw [he]
  simp [finsetSum_coeff,coeff_mul_C]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.pair_recover (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ x, G.Seq (g x))
    {V : Ultrafilter (α × ℕ)}
    (hD : ∀ R : α → ℕ → Prop, (∀ᶠ Xh in (V : Filter (α × ℕ)), R Xh.1 Xh.2) →
      ∃ δ : ℝ, 0<δ ∧ ∀ᶠ x in (U : Filter α), δ * N x ≤ ((range (N x)).filter (R x)).card)
    (hη : (G.pair d hd).Horiz η) {P : α × ℕ → ℝ[X]}
    (hP : ∀ Xh t, (P Xh).eval t = η (G.pairSample d (g Xh.1) Xh.2 t))
    (hf : E396Flat V (fun Xh => N Xh.1) P) :
    (∀ x y, G.pairSkew η x y = 0) ∧
    ∃ (S : α → ℝ → ℝ[X]) (T : α → ℝ[X]),
      (∀ x h t, (S x h).eval t =
        G.pairChar η (g x (t+h)) (G.mul (g x t) (G.offset (g x) h))) ∧
      (∀ x h, (T x).eval h = (S x h).coeff 1) ∧ E396ExtraFlat U N T := by
  obtain ⟨e,S,T,hT,hS,he⟩ := hη.pair_shift_polynomial hg
  obtain ⟨_,R,_,hR⟩ := hη.pairDiag.seq_poly hg
  let A := fun x => G.skewSlope η (g x)
  let γ := fun x => G.slope (g x)
  let c := fun x => (R x).coeff 1
  obtain ⟨q,B,hq,hB,h⟩ := hf.linear
  let D := fun (x : α) (h : ℕ) => ∃ z : ℤ,
    |(q:ℝ)*(c x+(T x).eval (h:ℝ)+∑ i,A x i*Int.fract ((h:ℝ)*γ x i))-z| * N x ≤ B
  have hh : ∀ᶠ Xh in (V : Filter (α × ℕ)), D Xh.1 Xh.2 := by
    filter_upwards [h] with Xh hx
    unfold D A γ c
    rw [he,← hη.pair_coeff (hg Xh.1) (hP Xh) (hR Xh.1) (hS Xh.1 Xh.2)]
    exact hx
  obtain ⟨δ,hδ,hD'⟩ := hD D hh
  obtain ⟨hA,hE⟩ := e396_recovery U (A:=A) (γ:=γ) (c:=c) hN hT (hnf.slope hg)
    ⟨q,B,δ,hq,hB,hδ,hD'⟩
  have hz := hnf.skew_flat hg hη hA
  refine ⟨hz,S,T,hS,he,hE (Eventually.of_forall ?_)⟩
  intro x i
  simp only [A,E396Nil.skewSlope,hz,sub_self]
end
end

               
section
open Polynomial Finset Filter

variable {α : Type*} {U : Ultrafilter α} {N : α → ℕ} {P Q : α → ℝ[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.add (hp : E396Flat U N P) (hq : E396Flat U N Q) :
    E396Flat U N (fun x => P x + Q x) := by
  obtain ⟨p,A,hp,hA,h⟩ := hp
  obtain ⟨q,B,hq,hB,h'⟩ := hq
  refine ⟨p*q,q*A+p*B,by positivity,by positivity,?_⟩
  filter_upwards [h,h'] with x hx hx'
  intro j hj
  obtain ⟨m,hm⟩ := hx j hj
  obtain ⟨n,hn⟩ := hx' j hj
  refine ⟨(q:ℤ)*m+p*n,?_⟩
  rw [coeff_add]
  push_cast
  let a := (p:ℝ)*(P x).coeff j - m
  let b := (q:ℝ)*(Q x).coeff j - n
  rw [show (p:ℝ)*q*((P x).coeff j + (Q x).coeff j) - ((q:ℝ)*m+p*n) = q*a+p*b by
    unfold a b; ring]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left hn (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.rat_mul (hp : E396Flat U N P) (c : ℚ) :
    E396Flat U N (fun x => C (c:ℝ)*P x) := by
  obtain ⟨p,A,hp,hA,h⟩ := hp
  have hc : (c.den:ℝ) * (c:ℝ) = c.num := by exact_mod_cast c.den_mul_eq_num
  refine ⟨c.den*p, |(c.num:ℝ)| * A,Nat.mul_pos c.den_pos hp,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro j hj
  obtain ⟨m,hm⟩ := hx j hj
  refine ⟨c.num*m,?_⟩
  rw [coeff_C_mul,Nat.cast_mul,Int.cast_mul,mul_mul_mul_comm (c.den:ℝ) p,hc,
    ← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.const (U : Ultrafilter α) (N : α → ℕ) (a : α → ℝ) :
    E396Flat U N (fun x => C (a x)) := by
  exact ⟨1,0,by decide,le_rfl,Eventually.of_forall (fun _ _ hj =>
    ⟨0,by simp [coeff_C,Nat.ne_of_gt hj]⟩)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.of_eval {R : α → ℝ[X]} (hp : E396Flat U N P)
    (he : ∀ x t, (R x).eval t = (P x).eval t) : E396Flat U N R := by
  have hh : R = P := funext fun x => Polynomial.funext (he x)
  exact hh.symm ▸ hp

                                           
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_poly_high (p : ℝ[X]) :=
  p - C (p.coeff 0) - C (p.coeff 1)*X

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_high_degree {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hd : 1 ≤ d) :
    (e396_poly_high p).natDegree ≤ d := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_sub_le _ _).trans (max_le hp (by simp))
  · exact (natDegree_C_mul_le _ _).trans (by simpa)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_high_eval (p : ℝ[X]) (t : ℝ) :
    (e396_poly_high p).eval t = p.eval t - p.coeff 0 - p.coeff 1*t := by
  simp [e396_poly_high]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_high_coeff (p : ℝ[X]) (j : ℕ) :
    (e396_poly_high p).coeff j = if 2 ≤ j then p.coeff j else 0 := by
  cases j with
  | zero => simp [e396_poly_high]
  | succ j =>
    cases j with
    | zero => simp [e396_poly_high]
    | succ j => simp [e396_poly_high]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_poly_round (q : ℕ) (p : ℝ[X]) : ℤ[X] :=
  ∑ j ∈ range (p.natDegree+1), C (round (q * p.coeff j)) * X^j

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_round_degree (q : ℕ) (p : ℝ[X]) :
    (e396_poly_round q p).natDegree ≤ p.natDegree := by
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro j hj
  exact (natDegree_C_mul_le _ _).trans
    (by rw [natDegree_X_pow]; exact Nat.le_of_lt_succ (mem_range.mp hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_round_coeff (q : ℕ) (p : ℝ[X]) (j : ℕ) :
    (e396_poly_round q p).coeff j = round (q*p.coeff j) := by
  by_cases hj : j ≤ p.natDegree
  · simp only [e396_poly_round,finsetSum_coeff,coeff_C_mul_X_pow]
    rw [sum_ite_eq_of_mem _ j _ (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · rw [coeff_eq_zero_of_natDegree_lt ((e396_poly_round_degree q p).trans_lt (not_le.mp hj)),
      coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
    simp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_poly_lift (I : ℤ[X]) : ℝ[X] := I.map (Int.castRingHom ℝ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_lift_eval (I : ℤ[X]) (n : ℤ) :
    (e396_poly_lift I).eval (n:ℝ) = ↑(I.eval n) := by
  rw [e396_poly_lift,eval_map]
  exact eval₂_at_apply (Int.castRingHom ℝ) n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_poly_lift_coeff (I : ℤ[X]) (j : ℕ) :
    (e396_poly_lift I).coeff j = (I.coeff j:ℝ) := by
  rw [e396_poly_lift,coeff_map]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.poly_split (hp : E396Flat U N P)
    (hz : ∀ x, (P x).coeff 0 = 0) :
    ∃ (q : ℕ) (A : ℝ) (I : α → ℤ[X]) (S : α → ℝ[X]), 0 < q ∧ 0 ≤ A ∧
      (∀ x, (I x).natDegree ≤ (P x).natDegree) ∧
      (∀ x, (S x).natDegree ≤ (P x).natDegree) ∧
      (∀ x t, (P x).eval t = (S x).eval t + (e396_poly_lift (I x)).eval t / q) ∧
      ∀ᶠ x in (U : Filter α), ∀ j, |(S x).coeff j| * (N x : ℝ)^j ≤ A := by
  obtain ⟨q,A,hq,hA,h⟩ := hp
  let I := fun x => e396_poly_round q (P x)
  let S := fun x => P x - C (q:ℝ)⁻¹ * e396_poly_lift (I x)
  refine ⟨q,A/q,I,S,hq,by positivity,fun x => e396_poly_round_degree q _,fun x => ?_,
    fun x t => ?_,?_⟩
  · exact (natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans
      (natDegree_map_le.trans (e396_poly_round_degree _ _))))
  · simp only [S,eval_sub,eval_mul,eval_C,div_eq_mul_inv]
    ring
  · filter_upwards [h] with x hx j
    simp only [S,I,coeff_sub,coeff_C_mul,e396_poly_lift_coeff,e396_poly_round_coeff]
    by_cases hj : j = 0
    · simpa [hj,hz] using (div_nonneg hA (by positivity : 0 ≤ (q:ℝ)))
    obtain ⟨z,hh⟩ := hx j (Nat.one_le_iff_ne_zero.mpr hj)
    rw [le_div_iff₀ (by positivity),mul_right_comm _ ((N x:ℝ)^j)]
    have he (r z : ℝ) : |r - (q:ℝ)⁻¹*z| * q = |q*r - z| := by
      conv_lhs => rhs; rw [← abs_of_pos (by positivity : 0 < (q:ℝ))]
      rw [← abs_mul]
      congr 1
      field_simp
    rw [he]
    exact (mul_le_mul_of_nonneg_right (round_le _ z) (by positivity)).trans hh


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_residue {q : ℕ} (hq : 0 < q) (c : ℚ) (I : ℤ[X]) {a n : ℤ}
    (hn : ((q*(c⁻¹).den:ℕ):ℤ) ∣ n-a) :
    ∃ z : ℤ, (z:ℝ) =
      ((e396_poly_lift I).eval (a:ℝ) - (e396_poly_lift I).eval (n:ℝ)) / q / c := by
  obtain ⟨k,hk⟩ := hn.trans (sub_dvd_eval_sub n a I)
  have hc : ((c⁻¹).den:ℝ) * (c:ℝ)⁻¹ = ((c⁻¹).num:ℝ) := by
    exact_mod_cast (Rat.den_mul_eq_num c⁻¹)
  refine ⟨-k*(c⁻¹).num,?_⟩
  rw [e396_poly_lift_eval,e396_poly_lift_eval,← Int.cast_sub,← neg_sub,hk]
  push_cast
  rw [← hc,div_eq_mul_inv,div_eq_mul_inv]
  field_simp
end

                   
section
open Function Finset Polynomial

variable {ι : Type} [DecidableEq ι] {G H : E396Nil ι} {C : G.Cover H}
    {χ : (ι → ℝ) → ℝ} {g : ℝ → ι → ℝ} {D ℓ : ℕ} {i : ι}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.lower_seq (C : G.Cover H) (hw : H.w = update G.w i ℓ)
    (hc : ∀ x, C.F.symm x = (D:ℝ)⁻¹ • update x i (χ x))
    (hg : G.Seq g) {P : ℝ[X]} (hp : P.natDegree ≤ ℓ) (he : ∀ t, P.eval t = χ (g t)) :
    H.Seq (fun t => C.F.symm (g t)) := by
  intro j
  rw [hw]
  by_cases hj : j = i
  · subst j
    rw [update_self]
    refine ⟨Polynomial.C (D:ℝ)⁻¹ * P,(natDegree_C_mul_le _ _).trans hp,fun t => ?_⟩
    dsimp only
    rw [hc,Pi.smul_apply,update_self,smul_eq_mul,eval_mul,eval_C,he]
  · rw [update_of_ne hj]
    obtain ⟨Q,hQ,hq⟩ := hg j
    refine ⟨Polynomial.C (D:ℝ)⁻¹ * Q,(natDegree_C_mul_le _ _).trans hQ,fun t => ?_⟩
    dsimp only
    rw [hc,Pi.smul_apply,update_of_ne hj,smul_eq_mul,eval_mul,eval_C,hq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.lower_affine (C : G.Cover H) (hw : H.w = update G.w i 1)
    (hc : ∀ x, C.F.symm x = (D:ℝ)⁻¹ • update x i (χ x))
    (hg : G.Seq g) (ha : ∃ a b : ℝ, ∀ t, χ (g t) = a + t*b) :
    H.Seq (fun t => C.F.symm (g t)) := by
  obtain ⟨a,b,he⟩ := ha
  apply C.lower_seq hw hc hg (P:=Polynomial.C b * X + Polynomial.C a)
  · rw [natDegree_add_C]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  · intro t
    rw [eval_add,eval_mul,eval_C,eval_C,eval_X,he]
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lower_weight {i : ι} (hw : H.w = update G.w i ℓ) (hi : ℓ < G.w i) :
    (∀ j, H.w j ≤ G.w j) ∧ H.w i < G.w i := by
  rw [hw,update_self]
  refine ⟨fun j => ?_,hi⟩
  by_cases hj : j = i
  · simpa [hj] using hi.le
  simp [hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.lower_sum [Fintype ι] (hw : H.w = update G.w i ℓ) (hi : ℓ < G.w i) :
    ∑ j, H.w j < ∑ j, G.w j := by
  have hh := E396Nil.lower_weight hw hi
  exact sum_lt_sum (fun j _ => hh.1 j) ⟨i,mem_univ _,hh.2⟩
end

                   
section
open Function Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι] {G H : E396Nil ι} {χ : (ι → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.lower (hχ : G.Horiz χ)
    (h : ∃ x, G.AgreeOne x 0 ∧ χ x ≠ 0) :
    ∃ (H : E396Nil ι) (C : G.Cover H) (i : ι) (D : ℕ),
      1 < G.w i ∧ 0 < D ∧ H.w = update G.w i 1 ∧
      (∀ x, C.F.symm x = (D:ℝ)⁻¹ • update x i (χ x)) ∧
      (∀ j, H.w j ≤ G.w j) ∧ (∑ j, H.w j < ∑ j, G.w j) ∧
      ∀ g : ℝ → ι → ℝ, G.Seq g → (∃ a b : ℝ, ∀ t, χ (g t) = a + t*b) →
        H.Seq (fun t => C.F.symm (g t)) := by
  obtain ⟨i,hi,hp,c,hc,hs⟩ := hχ.lower_idx h
  have hd : E396BiPoly true G.w 1 (fun x y => χ (G.mul x y) - χ x - χ y) := by
    unfold E396BiPoly
    simp only [hχ.law,add_sub_cancel_left,sub_self]
    exact .zero
  obtain ⟨H,C,D,hD,hw,hf⟩ := G.lower (by decide : 0 < 1) hi hp hχ.zero hc hs hd
  exact ⟨H,C,i,D,hi,hD,hw,hf,(E396Nil.lower_weight hw hi).1,E396Nil.lower_sum hw hi,
    fun _ hg => C.lower_affine hw hf hg⟩

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396WPoly.change_weights {w : ι → ℕ} {d : ℕ} {rat : Bool}
    (h : E396WPoly rat w d χ) (v : ι → ℕ) :
    ∃ r : ℕ, E396WPoly rat v r χ := by
  induction h with
  | const a ha => exact ⟨0,.const a ha⟩
  | var i => exact ⟨v i,.var i⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨s,hs⟩ := h₁
    obtain ⟨t,ht⟩ := h₂
    exact ⟨max s t,(hs.mono (le_max_left _ _)).add (ht.mono (le_max_right _ _))⟩
  | mul _ _ h₁ h₂ =>
    obtain ⟨s,hs⟩ := h₁
    obtain ⟨t,ht⟩ := h₂
    exact ⟨s+t,hs.mul ht⟩
  | mono _ _ h => exact h

omit [Fintype ι] [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pull_cover (hχ : H.Horiz χ) (C : G.Cover H) :
    G.Horiz (fun x => χ (C.F.symm x)) := by
  obtain ⟨d,h⟩ := hχ.poly
  obtain ⟨e,he⟩ := h.change_weights G.w
  exact ⟨⟨e,he.comp C.inv_poly⟩,fun x y => by rw [C.symm_mul,hχ.law]⟩
end

               
section
open Finset Polynomial Function Filter

variable {α : Type*} {ι : Type} [DecidableEq ι] {G H : E396Nil ι} {χ ψ : (ι → ℝ) → ℝ}
    {U : Ultrafilter α} {N : α → ℕ} {g : ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.seq_slot (G : E396Nil ι) (i : ι) (P : ℝ[X])
    (hp : P.natDegree ≤ G.w i) :
    G.Seq (fun t => G.epow (Pi.single i 1) (P.eval t)) := by
  let v : Unit → ℕ := fun _ => 1
  have hh : E396APoly v (G.w i) (fun z => P.eval (z ())) := by
    simp_rw [eval_eq_sum_range]
    refine E396WPoly.sum _ (fun j z => P.coeff j * z () ^ j) ?_
    intro j hj
    refine ((E396WPoly.num (w:=v) (d:=0) (P.coeff j)).mul
      ((E396WPoly.var (w:=v) ()).pow j)).mono ?_
    simp only [v,zero_add,one_mul]
    exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans hp
  intro j
  obtain ⟨Q,hQ,hq⟩ := (G.epow_poly (by simp) (G.single_low i 1) hh j).diag_polynomial
  exact ⟨Q,hQ,fun t => (hq t).symm⟩

                                                                        
                                                                    
                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def E396Nil.orbit_move (G : E396Nil ι) (i : ι) (c : ℚ) (q : ℕ)
    (I : ℤ[X]) (S : ℝ[X]) (a : ℤ) (g : ℝ → ι → ℝ) (t : ℝ) :=
  G.mul (G.mul (G.epow (Pi.single i 1) (-(S.eval t)/(c:ℝ))) (g t))
    (G.epow (Pi.single i 1)
      (((e396_poly_lift I).eval (a:ℝ) - (e396_poly_lift I).eval t) / q / c))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.orbit_move_seq (hg : G.Seq g) (i : ι) (c : ℚ) (q : ℕ)
    (I : ℤ[X]) (S : ℝ[X]) (a : ℤ)
    (hI : I.natDegree ≤ G.w i) (hS : S.natDegree ≤ G.w i) :
    G.Seq (G.orbit_move i c q I S a g) := by
  let A := C (-(c:ℝ)⁻¹) * S
  let L := e396_poly_lift I
  let B := C ((q:ℝ)⁻¹*(c:ℝ)⁻¹) * (C (L.eval (a:ℝ)) - L)
  have hA : A.natDegree ≤ G.w i := (natDegree_C_mul_le _ _).trans hS
  have hB : B.natDegree ≤ G.w i := (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_map_le.trans hI)))
  convert ((G.seq_slot i A hA).group_mul hg).group_mul (G.seq_slot i B hB) using 1
  funext t
  simp only [orbit_move,A,B,L,eval_mul,eval_C,eval_sub,div_eq_mul_inv]
  ring_nf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.orbit_move (hψ : G.Horiz ψ) (i : ι) (c : ℚ) (q : ℕ)
    (I : ℤ[X]) (S : ℝ[X]) (a : ℤ) (g : ℝ → ι → ℝ) (t : ℝ) :
    ψ (G.orbit_move i c q I S a g t) = ψ (g t) -
      (ψ (Pi.single i 1) / c) * (S.eval t + (e396_poly_lift I).eval t / q) +
      (ψ (Pi.single i 1) / c) * ((e396_poly_lift I).eval (a:ℝ) / q) := by
  rw [E396Nil.orbit_move,hψ.law,hψ.law,hψ.epow,hψ.epow]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.orbit_move_proj (G : E396Nil ι) (i : ι) (c : ℚ) {q : ℕ} (hq : 0 < q)
    (I : ℤ[X]) (S : ℝ[X]) (g : ℝ → ι → ℝ) {a n : ℤ}
    (hn : ((q*(c⁻¹).den:ℕ):ℤ) ∣ n-a) :
    G.proj (G.orbit_move i c q I S a g n) =
      G.proj (G.mul (G.epow (Pi.single i 1) (-(S.eval (n:ℝ))/(c:ℝ))) (g n)) := by
  obtain ⟨z,hz⟩ := e396_orbit_residue hq c I hn
  unfold E396Nil.orbit_move
  rw [← hz]
  apply G.proj_mul_int
  apply G.epow_lattice _ z
  intro j
  by_cases hj : j = i
  · exact ⟨1,by simp [hj]⟩
  exact ⟨0,by simp [hj]⟩


variable {f : α → ℝ → ι → ℝ}

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.cover_lift (hf : G.NoFlat U N f) (C : G.Cover H) :
    H.NoFlat U N (fun x t => C.F.symm (f x t)) := by
  intro ψ hψ hψ0 P hp
  have hn : (fun y => ψ (C.F.symm y)) ≠ 0 := by
    intro he
    apply hψ0
    funext y
    simpa using congrFun he (C.F y)
  exact hf _ (hψ.pull_cover C) hn P hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.orbit_move (hf : G.NoFlat U N f)
    (i : ι) (c : ℚ) (q : ℕ) (I : α → ℤ[X]) (S : α → ℝ[X]) (a : α → ℤ)
    {A : α → ℝ[X]} (hA : E396Flat U N A)
    (he : ∀ x t, (A x).eval t = (S x).eval t + (e396_poly_lift (I x)).eval t / q) :
    G.NoFlat U N (fun x => G.orbit_move i c q (I x) (S x) (a x) (f x)) := by
  intro ψ hψ hψ0 P hp hflat
  obtain ⟨r,hr⟩ := hψ.rat_value (e396_ratPoint_single i)
  let b := fun x => -((r:ℝ)/c * ((e396_poly_lift (I x)).eval (a x:ℝ) / q))
  refine hf ψ hψ hψ0 _ ?_ ((hflat.add (hA.rat_mul (r/c))).add (E396Flat.const U N b))
  intro x t
  simp only [eval_add,eval_mul,eval_C,hp,hψ.orbit_move,he,b,hr,Rat.cast_div]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.orbit_move_affine (hχ : G.Horiz χ)
    {i : ι} {c : ℚ} (hc : c ≠ 0) (hci : χ (Pi.single i 1) = c)
    (q : ℕ) (I : ℤ[X]) (S : ℝ[X]) (a : ℤ) {P : ℝ[X]}
    (hp : ∀ t, P.eval t = χ (g t))
    (he : ∀ t, (e396_poly_high P).eval t = S.eval t + (e396_poly_lift I).eval t / q) :
    ∃ r s : ℝ, ∀ t, χ (G.orbit_move i c q I S a g t) = r + t*s := by
  refine ⟨P.coeff 0 + (e396_poly_lift I).eval (a:ℝ)/q,P.coeff 1,fun t => ?_⟩
  rw [hχ.orbit_move,hci,div_self (by exact_mod_cast hc),← he,e396_poly_high_eval,← hp]
  ring
end

               
section
open Filter Finset Polynomial Topology
open scoped BigOperators

variable {α : Type*} {ι : Type} {G H : E396Nil ι} {U : Ultrafilter α}
    {N M : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.left_any (hf : G.NoFlat U N g) (a : α → ι → ℝ) :
    G.NoFlat U N (fun X t => G.mul (a X) (g X t)) := by
  intro χ hχ hχ0 P hp hflat
  refine hf χ hχ hχ0 _ ?_ (hflat.add (E396Flat.const U N fun X => -χ (a X)))
  intro X t
  rw [eval_add,eval_C,hp,hχ.law]
  ring

variable [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.distributed (A : G.Cover H)
    (h : H.Distributed U N (fun X t => A.F.symm (g X t))) :
    G.Distributed U N g := by
  intro f
  let φ : C(H.Space,G.Space) := ⟨A.down,A.down_cont⟩
  have he : H.haar (f.comp φ) = G.haar f := by
    refine H.haar_push φ ?_ f
    intro b
    refine ⟨A.F.symm b,?_⟩
    intro x
    obtain ⟨y,rfl⟩ := H.proj_surjective x
    change A.down (H.act (A.F.symm b) (H.proj y)) = G.act b (A.down (H.proj y))
    rw [H.act_proj,A.down_proj,A.down_proj,A.mul,Equiv.apply_symm_apply,G.act_proj]
  have hh := h (f.comp φ)
  rw [he] at hh
  simpa only [φ,ContinuousMap.comp_apply,ContinuousMap.coe_mk,A.down_proj,
    Equiv.apply_symm_apply] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Cover.ready_at (A : G.Cover H) (hr : H.Ready U)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, H.Seq (fun t => A.F.symm (g X t)))
    (hf : G.NoFlat U N g) (a : α → ι → ℝ) :
    G.Distributed U N (fun X t => G.mul (a X) (g X t)) := by
  refine A.distributed (hr _ _ hN ?_ ((hf.left_any a).cover_lift A))
  intro X
  simp only [A.symm_mul]
  exact (hg X).left_const _



                                                                      
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Adjusted (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) (b : ℕ) (z : ι → ℝ) (c : ℚ) (S : α → ℝ[X]) :=
  ∀ (M a : α → ℕ) (B : ℝ), 1 ≤ B → Tendsto M (U : Filter α) atTop →
    (∀ᶠ X in (U : Filter α), a X ≤ N X) →
    (∀ᶠ X in (U : Filter α), (N X:ℝ) ≤ B*M X) →
    G.Distributed U M (fun X t =>
      G.mul (G.epow z (((S X).eval (a X:ℝ) - (S X).eval ((b:ℝ)*t+a X))/c))
        (g X ((b:ℝ)*t+a X)))

variable [DecidableEq ι] {i : ι} {c : ℚ} {q : ℕ}
    {I : α → ℤ[X]} {S : α → ℝ[X]}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.adjusted_of_moved (hq : 0 < q)
    (A : G.Cover H) (hr : H.Ready U)
    (hseq : ∀ a X, G.Seq (G.orbit_move i c q (I X) (S X) a (g X)))
    (hl : ∀ a X, H.Seq (fun t => A.F.symm (G.orbit_move i c q (I X) (S X) a (g X) t)))
    (hf : ∀ a : α → ℤ, G.NoFlat U N
      (fun X => G.orbit_move i c q (I X) (S X) (a X) (g X))) :
    G.Adjusted U N g (q*(c⁻¹).den) (Pi.single i 1) c S := by
  let b := q*(c⁻¹).den
  have hb : 0 < b := Nat.mul_pos hq (Rat.den_pos _)
  intro M a B hB hM ha hN f
  let h := fun X t => G.orbit_move i c q (I X) (S X) (a X) (g X) ((b:ℝ)*t+a X)
  have hg : G.NoFlat U M h := by
    have ha' : ∀ᶠ X in (U : Filter α), |((a X:ℤ):ℝ)| ≤ B*M X := by
      filter_upwards [ha,hN] with X ha hN
      rw [Int.cast_natCast,Nat.abs_cast]
      exact (Nat.cast_le.mpr ha).trans hN
    simpa only [Int.cast_natCast] using
      (hf (fun X => a X)).reparam (fun X => hseq _ X) hb hB ha' hN
  have hl' (X) : H.Seq (fun t => A.F.symm (h X t)) :=
    (hl (a X) X).reparam b (a X)
  let k := fun X => G.epow (Pi.single i 1) ((S X).eval (a X:ℝ)/c)
  refine (A.ready_at hr hM hl' hg k f).congr' (Eventually.of_forall fun X => ?_)
  apply expect_congr rfl
  intro n _
  let m := b*n+a X
  have hn : (b:ℤ) ∣ (m:ℤ)-(a X:ℤ) := by
    simp [m]
  have he : h X n = G.orbit_move i c q (I X) (S X) (a X) (g X) (m:ℤ) := by
    simp [h,m]
  dsimp only [k]
  rw [he,← G.act_proj,G.orbit_move_proj _ c hq _ _ _ hn,G.act_proj,← G.assoc,
      ← G.epow_add]
  simp only [Int.cast_natCast,sub_div]
  simp only [m,Nat.cast_add,Nat.cast_mul,b,neg_div,sub_eq_add_neg]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.adjusted (hnf : G.NoFlat U N g) (hg : ∀ X, G.Seq (g X))
    {d : ℕ} (hd : ∀ i, G.w i ≤ d)
    (ih : ∀ H : E396Nil ι, (∀ i, H.w i ≤ d) → (∑ i,H.w i)<(∑ i,G.w i) → H.Ready U)
    {χ : (ι → ℝ) → ℝ} (hχ : G.Horiz χ)
    (hχ' : ∃ x, G.AgreeOne x 0 ∧ χ x ≠ 0)
    {P : α → ℝ[X]} (hp : ∀ X t, (P X).eval t=χ (g X t))
    (hf : E396Flat U N (fun X => e396_poly_high (P X))) :
    ∃ (b : ℕ) (z : ι → ℝ) (c : ℚ) (S : α → ℝ[X]) (A : ℝ), 0 < b ∧ 0 ≤ A ∧
      (∀ X, (S X).natDegree ≤ d) ∧
      (∀ᶠ X in (U : Filter α), ∀ j, |(S X).coeff j| * (N X : ℝ)^j ≤ A) ∧
      G.Adjusted U N g b z c S := by
  obtain ⟨H,A,_,_,_,_,_,_,hw,hs,hl⟩ := hχ.lower hχ'
  obtain ⟨i,hi,hpol,c,hc,hval⟩ := hχ.lower_idx hχ'
  have hci : χ (Pi.single i 1) = c := by simpa [hχ.zero] using hval 0 1
  have hpd (X) : (e396_poly_high (P X)).natDegree ≤ G.w i := by
    obtain ⟨Q,hQ,hq⟩ := (hg X).apply_poly hpol.real
    have := Polynomial.funext (p:=P X) (q:=Q) (fun t => (hp X t).trans (hq t).symm)
    rw [this]
    exact e396_poly_high_degree hQ hi.le


  obtain ⟨q,D,I,S,hq,hD,hI,hS,he,hB⟩ :=
    hf.poly_split (fun X => by simp [e396_poly_high_coeff])
  refine ⟨q*(c⁻¹).den,Pi.single i 1,c,S,D,Nat.mul_pos hq (Rat.den_pos _),hD,
    fun X => ((hS X).trans (hpd X)).trans (hd i),hB,?_⟩
  have hseq (a X) := E396Nil.orbit_move_seq (hg X) i c q (I X) (S X) a
    ((hI X).trans (hpd X)) ((hS X).trans (hpd X))
  exact E396Nil.adjusted_of_moved hq A (ih H (fun j => (hw j).trans (hd j)) hs)
    hseq (fun a X => hl _ (hseq a X) (hχ.orbit_move_affine hc hci q _ _ a (hp X) (he X)))
    (fun a => hnf.orbit_move i c q I S a hf he)
end

                 
section
open Filter Finset Polynomial Topology
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_change {P : ℝ[X]} {A x y N : ℝ} {d : ℕ}
    (hA : 0 ≤ A) (hN : 0 ≤ N) (hx : |x| ≤ N) (hy : |y| ≤ N)
    (hP : P.natDegree ≤ d) (hb : ∀ j, |P.coeff j| * N^j ≤ A) :
    |P.eval x - P.eval y| * N ≤ (d+1:ℝ) * (|x-y| * d * A) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP),eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hN).trans ?_
  rw [Finset.sum_mul]
  have h (j : ℕ) (hj : j ∈ range (d+1)) :
      |P.coeff j * x^j - P.coeff j * y^j| * N ≤ |x-y| * d * A := by
    by_cases hz : j = 0
    · simp [hz]
      positivity
    have hjd := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [← mul_sub,abs_mul]
    calc
      _ ≤ |P.coeff j| * (|x-y| *j*max |x| |y|^(j-1)) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (abs_pow_sub_pow_le ..) (abs_nonneg _)) hN
      _ ≤ |P.coeff j| * (|x-y| *d*N^(j-1)) * N := by gcongr; exact max_le hx hy
      _ = |x-y| * d * (|P.coeff j| * N^j) := by
        rw [← show N^(j-1)*N=N^j by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb j) (by positivity)
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] using sum_le_sum h


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_grid_modulus {A δ : ℝ} {d : ℕ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (P : ℝ[X]) (N a v : ℕ), 0 < N →
      P.natDegree ≤ d → (∀ j, |P.coeff j| * (N:ℝ)^j ≤ A) →
      v+a ≤ N → v*m ≤ N →
      |P.eval (a:ℝ) - P.eval ((v:ℝ)+a)| < δ := by
  obtain ⟨m,hm⟩ := exists_nat_gt (((d:ℝ)+1)*d*A/δ)
  have hm' : 0 < m := by
    exact_mod_cast (show (0:ℝ) < m from lt_of_le_of_lt (by positivity) hm)
  refine ⟨m,hm',?_⟩
  intro P N a v hN hp hb h₁ h₂
  have ha : |(a:ℝ)| ≤ N := by rw [Nat.abs_cast]; exact_mod_cast (show a ≤ N by omega)
  have hna : |(v:ℝ)+a| ≤ N := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast h₁
  have hl := e396_orbit_change hA (by positivity) ha hna hp hb
  rw [show (a:ℝ)-(v+a) = -v by ring,abs_neg,Nat.abs_cast] at hl
  have hv : (v:ℝ)*m ≤ N := by exact_mod_cast h₂
  rw [div_lt_iff₀ hδ] at hm
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ N*m by positivity)
  calc
    _ ≤ (d+1:ℝ) * (v*d*A) * m := by rw [← mul_assoc]; gcongr
    _ = (v:ℝ)*m*((d+1:ℝ)*d*A) := by ring
    _ ≤ N*((d+1:ℝ)*d*A) := by gcongr
    _ < N*(m*δ) := by gcongr
    _ = δ*(N*m:ℝ) := by ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.epow_slide {ι : Type} [Fintype ι] (G : E396Nil ι)
    (z : ι → ℝ) (c : ℚ) (f : C(G.Space,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x : ι → ℝ,
      |f (G.proj x) - f (G.proj (G.mul (G.epow z (t/c)) x))| ≤ ε := by
  have he : Continuous (G.epow z) := by
    let w : Unit → ℕ := fun _ => 1
    have hl (j : ι) (h : G.w j < 1) : z j = 0 := by have := G.pos j; omega
    have hp := G.epow_poly (rat:=false) (by simp) hl (E396WPoly.var (w:=w) ())
    exact continuous_pi fun i =>
      (hp i).continuous.comp (continuous_pi (f:=fun t : ℝ => fun _ : Unit => t)
        (fun _ => continuous_id))
  have hs : Continuous (fun t : ℝ => G.slide (G.epow z (t/c)) f) :=
    (G.slide_continuous f).comp (he.comp (continuous_id.div_const _))
  have := G.instCompact
  obtain ⟨δ,hδ,ht⟩ := Metric.continuous_iff.mp hs 0 ε hε
  refine ⟨δ,hδ,fun t h x => ?_⟩
  have hh := ht t (by simpa [Real.dist_eq] using h)
  simp only [zero_div,G.epow_zero,dist_eq_norm] at hh
  have hx := (ContinuousMap.norm_coe_le_norm _ (G.proj x)).trans hh.le
  simpa only [ContinuousMap.sub_apply,G.slide_apply,G.act_zero,G.act_proj,
    Real.norm_eq_abs,abs_sub_comm] using hx
end

                
section
open Filter Finset Topology
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_grid (f : ℕ → ℝ) (n b : ℕ) :
    ∑ i ∈ range (n*b), f i = ∑ r ∈ range n, ∑ j ∈ range b, f (r*b+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add,ih,sum_range_succ]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_chop (f : ℕ → ℝ) (b m l : ℕ) :
    ∑ n ∈ range (b*m*l), f n =
      ∑ i ∈ range m, ∑ r ∈ range b, ∑ j ∈ range l, f (b*j+(b*(i*l)+r)) := by
  rw [show b*m*l=m*(l*b) by ring,e396_orbit_grid]
  apply sum_congr rfl
  intro i _
  rw [e396_orbit_grid,sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  congr 1
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_total {f : ℕ → ℝ} {N b m : ℕ} {B ε : ℝ} (hB : 0 ≤ B)
    (hε : 0 ≤ ε) (hb : 0 < b) (hm : 0 < m)
    (hf : ∀ i, |f i| ≤ B)
    (h : ∀ i ∈ range m, ∀ r ∈ range b,
      |𝔼 j ∈ range (N/(b*m)), f (b*j+(b*(i*(N/(b*m)))+r))| ≤ ε) :
    |∑ n ∈ range N, f n| ≤ N*ε + (b*m:ℕ)*B := by
  let l := N/(b*m)
  let t := N % (b*m)
  have he : b*m*l+t=N := Nat.div_add_mod _ _
  conv_lhs => rw [← he,sum_range_add,e396_orbit_chop]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hc (i) (hi : i ∈ range m) (r) (hr : r ∈ range b) :
        |∑ j ∈ range l, f (b*j+(b*(i*l)+r))| ≤ ε*l := by
      by_cases hl : l = 0
      · simp [hl]
      have h' := h _ hi _ hr
      rw [expect_eq_sum_div_card,card_range,abs_div,Nat.abs_cast] at h'
      exact (div_le_iff₀ (by change 0 < (l:ℝ); positivity)).mp h'
    calc
      _ ≤ ∑ _i ∈ range m, ∑ _r ∈ range b, ε*l :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hc i hi)))
      _ = ((b*m*l:ℕ):ℝ)*ε := by simp; ring
      _ ≤ N*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast (show b*m*l ≤ N by omega)) hε
  · have ht : t < b*m := Nat.mod_lt _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hf _).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) hB

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_split {α : Type*} {U : Filter α} {N : α → ℕ} {f : α → ℕ → ℝ}
    {B a : ℝ} {b : ℕ} (hN : Tendsto N U atTop) (hb : 0 < b) (hB : 0 ≤ B)
    (hf : ∀ X n, |f X n-a| ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∀ i ∈ range m, ∀ r ∈ range b,
      ∀ᶠ X in U, |𝔼 j ∈ range (N X/(b*m)), (f X (b*j+(b*(i*(N X/(b*m)))+r))-a)| ≤ ε) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), f X n) U (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm,he⟩ := h (ε/2) (by positivity)
  have ht : ∀ᶠ X in U, ∀ i ∈ range m, ∀ r ∈ range b,
      |𝔼 j ∈ range (N X/(b*m)), (f X (b*j+(b*(i*(N X/(b*m)))+r))-a)| ≤ ε/2 :=
    (eventually_all_finset _).mpr fun i hi =>
      (eventually_all_finset _).mpr fun r hr => he i hi r hr
  have hn : Tendsto (fun X => (N X:ℝ)) U atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [ht,hn.eventually (eventually_gt_atTop (((b*m:ℕ):ℝ)*B/(ε/2))),
    hN.eventually (eventually_gt_atTop 0)] with X hx hlarge hp
  have hsum := e396_orbit_total (N:=N X) (f:=fun i => f X i-a)
    hB (by positivity) hb hm (hf X) hx
  rw [div_lt_iff₀ (by positivity)] at hlarge
  rw [Real.dist_eq,← expect_const (s:=range (N X)) (nonempty_range_iff.mpr hp.ne') a,
    ← expect_sub_distrib,expect_eq_sum_div_card,card_range,abs_div,Nat.abs_cast,
    div_lt_iff₀ (by positivity)]
  exact hsum.trans_lt (by linarith)
end

               
section
open Filter Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_length {α : Type*} {U : Filter α} {N : α → ℕ} {D : ℕ}
    (hN : Tendsto N U atTop) (hD : 0 < D) :
    Tendsto (fun X => N X/D) U atTop ∧
    ∀ᶠ X in U, (N X:ℝ) ≤ ((2*D:ℕ):ℝ) * (N X/D:ℕ) := by
  constructor
  · rw [tendsto_atTop]
    intro b
    filter_upwards [hN.eventually (eventually_ge_atTop (b*D))] with X hx
    exact (Nat.le_div_iff_mul_le hD).mpr hx
  · filter_upwards [hN.eventually (eventually_ge_atTop D)] with X hx
    have hh := Nat.div_add_mod (N X) D
    have hm := Nat.mod_lt (N X) hD
    have h1 : 1 ≤ N X/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa)
    have hl := Nat.mul_le_mul_left D h1
    rw [mul_one] at hl
    have : N X ≤ 2*D*(N X/D) := by rw [mul_assoc]; omega
    exact_mod_cast this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_bounds {b m i r M N j : ℕ}
    (hi : i ∈ range m) (hr : r ∈ range b) (hj : j ∈ range M) (hN : b*m*M ≤ N) :
    b*j+(b*(i*M)+r) ≤ N ∧ b*j*m ≤ N := by
  rw [mem_range] at hi hr hj
  constructor
  · have hh := Nat.mul_le_mul_left M (Nat.succ_le_of_lt hi)
    have hl := Nat.mul_le_mul_left b (show i*M+j+1 ≤ m*M by
      rw [mul_comm M, mul_comm M m,Nat.succ_mul] at hh
      omega)
    rw [Nat.mul_succ,mul_add b (i*M),← mul_assoc b m M] at hl
    omega
  · rw [mul_right_comm]
    exact (Nat.mul_le_mul_left (b*m) hj.le).trans hN
end

                
section
open Filter Finset Polynomial Topology
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_orbit_compare {n : ℕ} (hn : 0 < n) {f g : ℕ → ℝ} {a ε : ℝ}
    (h : |(𝔼 i ∈ range n, g i) - a| < ε/2)
    (hx : ∀ i ∈ range n, |f i-g i| ≤ ε/2) :
    |𝔼 i ∈ range n, (f i-a)| ≤ ε := by
  have hh : |(𝔼 i ∈ range n, f i) - (𝔼 i ∈ range n, g i)| ≤ ε/2 := by
    rw [← expect_sub_distrib,expect_eq_sum_div_card,card_range,abs_div,Nat.abs_cast,
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hx).trans ?_)
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [expect_sub_distrib,expect_const (nonempty_range_iff.mpr hn.ne')]
  exact (abs_sub_le _ _ _).trans ((add_le_add hh h.le).trans (by linarith))

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
    {N : α → ℕ} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Adjusted.distributed (hN : Tendsto N (U : Filter α) atTop)
    {b d : ℕ} {z : ι → ℝ} {c : ℚ} {S : α → ℝ[X]} {A : ℝ}
    (hb : 0 < b) (hA : 0 ≤ A) (hs : ∀ X, (S X).natDegree ≤ d)
    (hS : ∀ᶠ X in (U : Filter α), ∀ j, |(S X).coeff j| * (N X : ℝ)^j ≤ A)
    (h : G.Adjusted U N g b z c S) : G.Distributed U N g := by
  intro f
  have := G.instCompact
  refine e396_orbit_split (B:=‖f‖+‖G.haar f‖) hN hb (by positivity) ?_ ?_
  · intro X n
    rw [← Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) le_rfl)
  intro ε hε
  obtain ⟨δ,hδ,hi⟩ := G.epow_slide z c f (half_pos hε)
  obtain ⟨m,hm,hu⟩ := e396_orbit_grid_modulus (d:=d) hA hδ
  refine ⟨m,hm,?_⟩

  intro i him r hr
  let M := fun X => N X/(b*m)
  let a := fun X => b*(i*M X)+r
  have hD : 0 < b*m := Nat.mul_pos hb hm
  obtain ⟨hl,hm'⟩ := e396_orbit_length hN hD
  have hpart (X) (j) (hj : j ∈ range (M X)) :
      b*j+a X ≤ N X ∧ b*j*m ≤ N X :=
    e396_orbit_bounds him hr hj (Nat.mul_div_le _ _)
  have ha : ∀ᶠ X in (U : Filter α), a X ≤ N X := by
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with X hx
    simpa using (hpart X 0 (mem_range.mpr hx)).1
  have hb' : (1:ℝ) ≤ ((2*(b*m):ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ 2*(b*m) by omega)
  have he := h M a _ hb' hl ha hm' f
  filter_upwards [(Metric.tendsto_nhds.mp he) _ (half_pos hε),
    hl.eventually (eventually_gt_atTop 0),hN.eventually (eventually_gt_atTop 0),hS]
    with X hx hM hn hSX
  rw [Real.dist_eq] at hx
  refine e396_orbit_compare hM hx ?_
  intro j hj
  have hδ' := hu _ _ _ _ hn (hs X) hSX (hpart X j hj).1 (hpart X j hj).2
  have hh := hi _ hδ' (g X ((b*j+a X:ℕ):ℝ))
  simpa only [a,M,Nat.cast_add,Nat.cast_mul] using hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.lower [DecidableEq ι] (hnf : G.NoFlat U N g)
    (hN: Tendsto N (U : Filter α) atTop) (hg:∀ X, G.Seq (g X))
    {d : ℕ} (hd:∀ i, G.w i ≤ d)
    (ih:∀ H : E396Nil ι, (∀ i, H.w i ≤ d) → (∑ i,H.w i)<(∑ i,G.w i) → H.Ready U)
    {χ : (ι → ℝ) → ℝ} (hχ:G.Horiz χ) (hχ':∃ x, G.AgreeOne x 0 ∧ χ x ≠ 0)
    {P : α → ℝ[X]} (hp:∀ X t, (P X).eval t=χ (g X t))
    (hf:E396Flat U N (fun X=>e396_poly_high (P X))) : G.Distributed U N g := by
  obtain ⟨_,_,_,_,_,hb,hA,hs,hS,h⟩ := hnf.adjusted hg hd ih hχ hχ' hp hf
  exact h.distributed hN hb hA hs hS
end

                    
section
open Finset Filter Polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396ExtraFlat.high_of_derivative {α : Type*} {U : Ultrafilter α}
    {N : α → ℕ} {R T : α → ℝ[X]} {d : ℕ}
    (hf : E396ExtraFlat U N T) (hd : ∀ X, (R X).natDegree ≤ d)
    (he : ∀ X j, 1 ≤ j → (T X).coeff j = (R X).derivative.coeff j) :
    E396Flat U N (fun X => e396_poly_high (R X)) := by
  obtain ⟨q,B,hq,hB,h⟩ := hf
  refine ⟨d.factorial*q,d.factorial*B,by positivity,by positivity,?_⟩
  filter_upwards [h] with x hx
  intro j hj
  rw [e396_poly_high_coeff]
  by_cases hj' : 2 ≤ j
  · rw [ite_eq_left hj']
    by_cases hjd : j ≤ d
    · obtain ⟨z,hz⟩ := hx (j-1) (by omega)
      rw [he x _ (by omega), coeff_derivative, Nat.sub_add_cancel hj,
        ← Nat.cast_one (R:=ℝ), ← Nat.cast_add, Nat.sub_add_cancel hj] at hz
      have ht : e396_wdist ((j:ℝ)*(q*(R x).coeff j)) * (N x:ℝ)^j ≤ B := by
        rw [show (j:ℝ)*(q*(R x).coeff j) = q*((R x).coeff j*j) by ring, e396_wdist_eq]
        exact (mul_le_mul_of_nonneg_right (round_le _ z) (by positivity)).trans hz
      have hh := e396_wdist_divisor hj hjd (by positivity) hB ht
      rw [← mul_assoc, ← Nat.cast_mul, e396_wdist_eq] at hh
      exact ⟨_,hh⟩
    rw [coeff_eq_zero_of_natDegree_lt ((hd x).trans_lt (lt_of_not_ge hjd))]
    exact ⟨0,by simp; positivity⟩
  rw [ite_eq_right hj']
  exact ⟨0,by simp; positivity⟩
end

                 
section
open Filter Finset Topology Polynomial
open scoped BigOperators Classical
noncomputable section

variable {α : Type*} {ι : Type} [Fintype ι] {G : E396Nil ι} {U : Ultrafilter α}
  {N : α → ℕ} {g : α → ℝ → ι → ℝ} {d : ℕ}
  {hd : ∀ i, G.w i ≤ d} {η : (G.PairIdx d → ℝ) → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.pair_nonzero (hnf : G.NoFlat U N g) (hg : ∀ x, G.Seq (g x))
    {V : Ultrafilter (α × ℕ)} (hV : V.map Prod.fst = U)
    (hη : (G.pair d hd).Horiz η) (hη' : η ≠ 0) {P : α × ℕ → ℝ[X]}
    (hP : ∀ Xh t, (P Xh).eval t = η (G.pairSample d (g Xh.1) Xh.2 t))
    (hf : E396Flat V (fun Xh => N Xh.1) P)
    {Q : (ι → ℝ) → ℝ} (hQ : G.Horiz Q)
    (he : ∀ x y, G.AgreeOne x y → G.pairChar η x y = Q x - Q y) :
    ∃ x, G.AgreeOne x 0 ∧ Q x ≠ 0 := by
  by_contra! hz
  have heq (x y) (h : G.AgreeOne x y) : η (G.pairProj d x y) = η (G.pairProj d y y) := by
    have ha : G.AgreeOne (G.mul x (G.inv y)) 0 := by
      rw [← G.mul_inv y]
      exact G.agreeOne_mul h (G.agreeOne_refl _)
    have h' := hz _ ha
    rw [hQ.law,hQ.inv,← sub_eq_add_neg] at h'
    exact sub_eq_zero.mp ((he x y h).trans h')
  have hn : (fun x => η (G.pairProj d x x)) ≠ 0 := by
    intro h
    apply hη'
    ext z
    obtain ⟨x,y,hxy,rfl⟩ := G.pair_surj d z
    exact (heq x y hxy).trans (congrFun h y)
  obtain ⟨_,R,_,hR⟩ := hη.pairDiag.seq_poly hg
  have hPR : P = fun Xh => R Xh.1 := by
    ext1 Xh
    apply Polynomial.funext
    intro t
    rw [hP,hR,E396Nil.pairSample]
    exact heq _ _ ((hg Xh.1).pair_agree t Xh.2)
  apply hnf _ hη.pairDiag hn R hR
  rw [← hV]
  rw [hPR] at hf
  obtain ⟨q,B,hq,hB,h⟩ := hf
  exact ⟨q,B,hq,hB,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_pair_derivative (R T : ℝ[X]) (S : ℝ → ℝ[X]) (c : ℝ → ℝ)
    (he : ∀ h t, (S h).eval t = R.eval (t+h) - (R.eval t + c h))
    (hT : ∀ h, T.eval h = (S h).coeff 1) (j : ℕ) (hj : 1 ≤ j) :
    T.coeff j = R.derivative.coeff j := by
  have hs (h) : S h = R.comp (X + C h) - (R + C (c h)) := by
    apply Polynomial.funext
    intro t
    simp [he,eval_comp]
  have hc (p : ℝ[X]) : p.coeff 1 = p.derivative.eval 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_derivative]
    simp
  have ht : T = R.derivative - C (R.derivative.eval 0) := by
    apply Polynomial.funext
    intro h
    rw [hT,hc,hs]
    simp [derivative_comp,eval_comp]
  rw [ht,coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.pair_derivative {Q : (ι → ℝ) → ℝ} (hQ : G.Horiz Q)
    (he : ∀ x y, G.AgreeOne x y → G.pairChar η x y = Q x - Q y)
    {R T : α → ℝ[X]} {S : α → ℝ → ℝ[X]} (hg : ∀ x, G.Seq (g x))
    (hR : ∀ x t, (R x).eval t = Q (g x t))
    (hS : ∀ x h t, (S x h).eval t =
      G.pairChar η (g x (t+h)) (G.mul (g x t) (G.offset (g x) h)))
    (hT : ∀ x h, (T x).eval h = (S x h).coeff 1) :
    ∀ x j, 1 ≤ j → (T x).coeff j = (R x).derivative.coeff j := by
  intro x
  apply e396_pair_derivative _ _ (S x) (fun h => Q (G.offset (g x) h)) _ (hT x)
  intro h t
  rw [hS,he _ _ ((hg x).offset_agree t h),hQ.law,hR,hR]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.step (hnf : G.NoFlat U N g)
    (hN : Tendsto N (U : Filter α) atTop) (hg : ∀ X, G.Seq (g X))
    (hd : ∀ i, G.w i ≤ d) (hd1 : 1 < d) (iht : (G.truncate d).Ready U)
    (ihp : ∀ V : Ultrafilter (α × ℕ), (G.pair d hd).Ready V)
    (ihl : ∀ H : E396Nil ι, (∀ i, H.w i ≤ d) → (∑ i,H.w i)<(∑ i,G.w i) → H.Ready U) :
    G.Distributed U N g := by
  by_contra hf
  obtain ⟨V,χ,P,hV,hD,hχ,hχ',hP,hF⟩ := hnf.pair_flat hN hg hd hd1 iht ihp hf
  obtain ⟨hz,S,T,hS,hT,he⟩ := hnf.pair_recover hN hg hD hχ hP hF
  obtain ⟨Q,hQ,hq⟩ := hχ.pair_extension hz
  have hn := hnf.pair_nonzero hg hV hχ hχ' hP hF hQ hq
  obtain ⟨b,R,hb,hR⟩ := hQ.seq_poly hg
  exact hf (hnf.lower hN hg hd ihl hQ hn hR
    (he.high_of_derivative hb (hQ.pair_derivative hq hg hR hS hT)))
end
end

              
section
open Filter Finset Topology
open scoped BigOperators
noncomputable section

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ready_bounded (d : ℕ) :
    ∀ {α : Type*} {ι : Type} [Fintype ι] (G : E396Nil ι),
      (∀ i, G.w i ≤ d) → ∀ U : Ultrafilter α, G.Ready U := by
  induction d with
  | zero =>
    intro α ι _ G hd U
    exact G.ready_one (fun i => (hd i).trans zero_le_one) U
  | succ d ih =>
    intro α ι _ G hd U
    suffices ∀ b : ℕ, ∀ H : E396Nil ι, (∀ i, H.w i ≤ d+1) →
        (∑ i,H.w i) < b → H.Ready U from
      this _ G hd (Nat.lt_succ_self _)
    intro b
    induction b with
    | zero =>
      intro H _ hb
      exact False.elim (Nat.not_lt_zero _ hb)
    | succ b ihb =>
      intro H hD hb
      by_cases h : d+1 ≤ 1
      · exact H.ready_one (fun i => (hD i).trans h) U
      intro N g hN hg hnf
      apply hnf.step hN hg hD (lt_of_not_ge h)
      · exact ih _ (fun i => Nat.le_of_lt_succ i.property) U
      · exact fun V => ih _ (fun i => Nat.le_of_lt_succ (H.pair_lt hD i)) V
      · intro K hK hl
        exact ihb K hK (hl.trans_le (Nat.le_of_lt_succ hb))

                                                                                     
                                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ready {α : Type*} {ι : Type} [Fintype ι] (G : E396Nil ι)
    (U : Ultrafilter α) : G.Ready U :=
  E396Nil.ready_bounded (∑ i,G.w i) G
    (fun i => single_le_sum (f:=G.w) (fun _ _ => Nat.zero_le _) (mem_univ i)) U
end
end

               
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {P : ℕ → ℕ} [∀ X, NeZero (P X)] {w : E396Window}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.modelStep (k : ℕ) (ht : Tendsto P w.base atTop) : ModelStep k w P := by
  intro ι fi di G g hg hp hbal
  have := G.instCompact
  refine ⟨G.midKernel k, hbal.anchorLaw ht hg hp (E396Nil.ready _ _)
    (E396Nil.ready _ _) (hbal.decouple ht hg hp k (E396Nil.ready _ _)),?_⟩
  exact hbal.midTransfer ht hg hp (E396Nil.ready _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.readoutStep (d : ℕ) (ht : Tendsto P w.base atTop) : E396Nil.ReadoutStep w d P :=
  E396Anchor.readoutStep (fun _ h => E396Mid.exact_defect d h) (modelStep _ ht)
end
end

                
section
open Function Finset Filter Topology E396Rank E396Nil
open scoped BigOperators

section

variable {ι : Type} [Fintype ι] {G : E396Nil ι} {d : ℕ} {P : ℕ → ℕ} [∀ X, NeZero (P X)]
    {w : E396Window} {g : ℕ → ℝ → ι → ℝ} {φ : Arr fun X => ZMod (P X)} {δ : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.HasReadout.test (h : G.HasReadout d w g φ δ) (hd : 1 ≤ d)
    (hw : ∀ i, G.w i < d) (hg : ∀ X, G.Seq (g X)) (hp : ∀ X, G.Period (g X) (P X))
    (hδ : 3*(2^(d+1) * ((d+1:ℕ)*δ)) < 1) :
    ∃ v, CyclicTest (d+1) P v ∧ ∀ᶠ X in w.base, err (φ X) (v X) ≤ e396_repair_cost d δ := by
  classical
  obtain ⟨T,top,comp,sep,π,act,D,F,H,hF,hu,he,hz⟩ := h
  obtain ⟨G',hw',R,hm⟩ :=
    H.cyclic_model hu (e396_character_read hu he) hd (fun i => (hw i).le) hδ
  let Y (X : ℕ) (g' : ℝ → Option ι → ℝ) :=
    err (φ X) (fun x => F (R (G'.proj (g' x.val)))) ≤ e396_repair_cost d δ
  let Z (X : ℕ) := ∃ g', G'.Seq g' ∧ G'.Period g' (P X) ∧ Y X g'
  have hev : ∀ᶠ X in w.base, Z X := by
    filter_upwards [hz] with X hz
    obtain ⟨z,hz,hD,hf⟩ := hz
    exact hm (hg X) (hp X) hz hD hf
  have hh (X) : ∃ g', G'.Seq g' ∧ G'.Period g' (P X) ∧ (Z X → Y X g') := by
    by_cases h : Z X
    · obtain ⟨g',hg',hp',hy⟩ := h
      exact ⟨g',hg',hp',fun _ => hy⟩
    exact ⟨fun _ => 0,G'.seq_const 0,fun _ => rfl,fun hh => (h hh).elim⟩
  choose g' hg' hp' hy using hh
  refine ⟨fun X x => F (R (G'.proj (g' X x.val))),?_,hev.mono hy⟩
  exact ⟨Option ι,inferInstance,G',hw',F ∘ R,hF.comp R.continuous,fun _ => hu _,
    g',hg',hp',fun _ _ => rfl⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.ReadoutStep.cyclic (h : ReadoutStep w d P) (hd : 1 ≤ d)
    (hp : ∀ X, (P X).Prime) (ht : Tendsto P w.base atTop) :
    CyclicStep w d P := by
  intro φ hφ ha ε hε
  obtain ⟨δ,hδ,hl,hr⟩ := e396_repair_threshold d ε hε
  obtain ⟨η,hη,h⟩ := h δ hδ
  obtain ⟨ι,fi,de,G,hw,g,F,hg,hp',hb,hF,hu,hc⟩ := ha.balanced_model hp ht hη
  have hz := h ι G hw g F φ hg hp' hb hF hu hφ hc
  obtain ⟨v,hv,he⟩ := hz.test hd hw hg hp' hl
  exact ⟨v,hv,he.mono fun _ he => he.trans hr⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.finiteInverse_of_readout (w : E396Window) (hd : 1 ≤ d)
    (h : ∀ (P : ℕ → ℕ) [∀ X, NeZero (P X)],
      (∀ X, (P X).Prime) → Tendsto P w.base atTop →
      ∀ i, 1 ≤ i → i < d → ReadoutStep w i P) :
    FiniteInverse d :=
  finiteInverse_of_steps w hd (fun P _ hp ht i hi hdi =>
    (h P hp ht i hi hdi).cyclic hi hp ht)

end
end

            
section
open Filter

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.finiteInverse (w : E396Window) {d : ℕ} (hd : 1 ≤ d) : FiniteInverse d :=
  finiteInverse_of_readout w hd (fun _ _ _ ht _ _ _ => readoutStep _ ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Window.SuperProjection.structured {w : E396Window} {d u : ℕ} {H B : ℕ → ℕ}
    {x : w.A} (hf : w.SuperProjection d u H x)
    (hw : w.harmonic B) (h : lowDigitLong id B) (hd : 2 ≤ d) (z : ℕ → ℤ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : w.A, (0 ≤ y ∧ y ≤ 1) ∧ w.blockNil d H z y ∧ w.E ((x-y)^2) < ε :=
  hf.nil_approx hw h (E396Nil.finiteInverse w (by omega)) hd z ε hε
end

              
section
noncomputable section

variable {ι κ μ : Type} {A : E396Nil ι} {G : E396Nil κ} {H : E396Nil μ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Nil.Morphism (A : E396Nil ι) (G : E396Nil κ) where
  F : (ι → ℝ) → κ → ℝ
  mul : ∀ x y, F (A.mul x y) = G.mul (F x) (F y)
  poly : ∀ i, ∃ d, E396RPoly A.w d (fun x => F x i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.Filtered (a : A.Morphism G) := E396WMap true A.w G.w a.F

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.Integral (a : A.Morphism G) := ∀ x, e396_intPoint x → e396_intPoint (a.F x)

variable (a : A.Morphism G)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.zero : a.F 0 = 0 := by
  have he := a.mul 0 0
  rw [A.zero_mul] at he
  have h := congrArg (G.mul (G.inv (a.F 0))) he
  rw [G.inv_mul,G.inv_mul_cancel] at h
  exact h.symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.inv (x) : a.F (A.inv x) = G.inv (a.F x) := by
  simpa only [← a.mul,A.mul_inv,a.zero,G.mul_zero] using
    (G.inv_mul_cancel (a.F x) (a.F (A.inv x))).symm

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.continuous : Continuous a.F :=
  continuous_pi fun i => (a.poly i).choose_spec.continuous

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.Morphism.ident (A : E396Nil ι) : A.Morphism A :=
  ⟨id,fun _ _ => rfl,fun i => ⟨A.w i,.var i⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.filtered_ident (A : E396Nil ι) :
    (Morphism.ident A).Filtered := E396WMap.id

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Morphism.integral_ident (A : E396Nil ι) :
    (Morphism.ident A).Integral := fun _ h => h
end
end
