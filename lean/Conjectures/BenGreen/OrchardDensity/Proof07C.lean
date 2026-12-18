import Conjectures.BenGreen.OrchardDensity.Proof07B

noncomputable section
section
section SourceAtomLaw
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
variable {g : B.Carrier → ℝ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.all_or_none (h : Regular T v ν) (hS : Setting S k)
    (hg : B.Measured D (Rooted.extended v g)) (hb : Binary D g)
    (f : Row d) (he : ∀ p : B.Node, B.chosen D p → ∀ i j, g (B.atRole p i) = 1 →
      (g (B.atRole p j) = 1 ↔ f (v (B.atRole p j)) = 0)) :
    ∀ p : B.Node, B.chosen D p → ∀ i j, g (B.atRole p i) = g (B.atRole p j) := by
  intro p hp
  have hp' (i) (hi : g (B.atRole p i) = 1) (j) : g (B.atRole p j) = 1 := by
    by_contra hn
    have hu (b) (hch : B.chosen D b)
        (hh : ∀ i, g (B.atRole b i) = g (B.atRole p i)) :
        f (v (B.atRole b i)) = 0 ∧ ∀ l, l ≠ i → f (v (B.atRole b l)) ≠ 0 := by
      have hh' := he b hch i
      have hb' := (hh i).trans hi
      have h₀ := (hh' i hb').mp hb'
      refine ⟨h₀,?_⟩
      intro l hl hzero
      have heq : f (v (B.atRole b j)) = f (v (B.atRole b l)) :=
        row_constant (Cut.injective_role P b) (row_redraw h.list.redraws f b hch)
          hl (hzero.trans h₀.symm) j
      exact hn ((hh j).symm.trans ((hh' j hb').mpr (heq.trans hzero)))
    exact h.no_isolated hS hg hb hp i f hu
  intro i j
  rcases hb _ (P.good.chosen_live hp i) with hi|hi
  · rcases hb _ (P.good.chosen_live hp j) with hj|hj
    · exact hi.trans hj.symm
    · exact (hp' j hj i).trans hj.symm
  · exact hi.trans (hp' i hi j).symm
end OrchardTriple.FiniteRank
end
end SourceAtomLaw
section SourceTagLift
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
variable {f y : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def CloseZero (v : B.Decoration d) (f y : Row d) (l : B.Carrier) (j : ℕ) :=
  f (v l) = 1 ∧ |y (v l)| < dyad j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flag_mono {l : B.Carrier} {j b : ℕ} (hj : j ≤ b) (h : CloseZero v f y l b) :
    CloseZero v f y l j := by
  refine ⟨h.1,h.2.trans_le ?_⟩
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Tag (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :=
  gate (f (v l) = 1 ∧ y (v l) = 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def steps (v : B.Decoration d) (f y : Row d) (ν : ℕ → ℕ) (n : ℕ) (p : B.Node) (i : Fin 3) :=
  gate (CloseZero v f y (B.atRole p i) (ν n))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tag_bits (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :
    Tag v f y l = 0 ∨ Tag v f y l = 1 := by unfold Tag gate;split <;> simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tag_eq (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :
    Tag v f y l = 1 ↔ f (v l) = 1 ∧ y (v l) = 0 := by simp [Tag,gate]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tag_bound (v : B.Decoration d) (f y : Row d) (l : B.Carrier) :
    |Tag v f y l| ≤ 1 := by rcases tag_bits v f y l with h|h <;> rw [h] <;> norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem step_bound (v : B.Decoration d) (f y : Row d) (ν : ℕ → ℕ) (n : ℕ) (p : B.Node)
    (i : Fin 3) : |steps v f y ν n p i| ≤ 1 := by unfold steps gate;split <;> norm_num
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Detect (B : Rooted S) (v : B.Decoration d) (f y : Row d) (q : ℕ → Index) (ν : ℕ → ℕ) :=
  ∀ (x : Index) (i : Fin 3),
    (∀ j, ∀ᶠ n in U, CloseZero v f y (B.atRole (B.lookup (q n + x)) i) j) →
      ∀ᶠ n in U, CloseZero v f y (B.atRole (B.lookup (q n + x)) i) (ν n)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem detected (v : B.Decoration d) (f y : Row d) (J : ℕ)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ n in U, Q j n) :
    ∃ ν : ℕ → ℕ, Tendsto ν U atTop ∧ (∀ᶠ n in U, Q (ν n) n) ∧
      Typical (fun t : Root (Window.Cells J) => Window.Interior J t →
        Detect B v f y (Window.centers J t) ν) := by
  let A (i : Fin 3) (j : ℕ) : Mask (Window.Cells J) :=
    fun n a => CloseZero v f y (B.atRole (B.lookup (Window.decode J n a)) i) j
  obtain ⟨ν,hν,hν',hc⟩ := capture A (fun _ _ _ h _ _ => flag_mono h) Q hQ
  refine ⟨ν,hν,hν',?_⟩
  have ht := Typical.all (fun x : Index =>
    Typical.all (fun i => (hc i).move ((Window.plane J).translate x)))
  apply ht.mono
  intro t hh hi x i hu
  have h := hh x i (by
    intro j
    filter_upwards [hu j,Window.shift J hi x] with n hn he
    unfold A move
    rw [he]
    exact hn)
  filter_upwards [h,Window.shift J hi x] with n hn he
  unfold A move at hn
  rwa [he] at hn
variable {q : ℕ → Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rooted.Transport.copied (h : Transport B B' G q) (p : B'.Node) :
    ∀ᶠ n in U, B.lookup (q n + p) = B.copyNode q p n := by
  filter_upwards [h.copy p] with n hn
  rw [← hn,lookup,dif_pos (B.copyNode q p n).property]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rowContinuous (f : Row d) : Continuous f := f.continuous_of_finiteDimensional
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem bit_limit {u : ℕ → ℝ} {a : ℝ} (h : Tendsto u U (𝓝 a))
    (hb : ∀ᶠ n in U, u n = 0 ∨ u n = 1) :
    (a = 0 ∨ a = 1) ∧ ∀ᶠ n in U, u n = a := by
  rcases Ultrafilter.eventually_or.mp hb with ha|ha
  · have he : a = 0 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
    exact ⟨Or.inl he,he.symm ▸ ha⟩
  · have he : a = 1 := tendsto_nhds_unique h (tendsto_const_nhds.congr' (ha.mono fun _ h => h.symm))
    exact ⟨Or.inr he,he.symm ▸ ha⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rooted.Transport.transfers_tag (h : Transport B B' G q)
    (hu : Tendsto ν U atTop) (hc : Detect B v f y q ν) (hw : OldLimit B B' D q v w)
    (hb : Block D v f H) (p : B'.Node) (i : Fin 3) (hl : B'.live D (B'.atRole p i)) :
    ∀ᶠ n in U, steps v f y ν n (B.copyNode q p n) i = Tag w f y (B'.atRole p i) := by
  let l := B'.atRole p i
  let L' (n : ℕ) := B.atRole (B.copyNode q p n) i
  have hf : Tendsto (fun n => f (v (L' n))) U (𝓝 (f (w l))) :=
    ((rowContinuous f).tendsto _).comp (hw p i hl)
  have hy : Tendsto (fun n => |y (v (L' n))|) U (𝓝 |y (w l)|) :=
    (((rowContinuous y).tendsto _).comp (hw p i hl)).abs
  have h₀ := (bit_limit hf ((h.copy_live p i).mp hl |>.mono fun n hn => hb.1 _ hn)).2
  by_cases ht : f (w l) = 1 ∧ y (w l) = 0
  · have hc' := hc p i (by
      intro j
      have hh := hy.eventually (gt_mem_nhds (show |y (w l)| < dyad j by
        rw [ht.2,abs_zero]; exact dyad_pos _))
      filter_upwards [hh,h₀,h.copied p] with n hn he hq
      rw [hq]
      exact ⟨he.trans ht.1,hn⟩)
    filter_upwards [hc',h.copied p] with n hn hq
    rw [hq] at hn
    exact (gate_of hn).trans (gate_of ht).symm
  · have hh : ∀ᶠ n in U, ¬ CloseZero v f y (L' n) (ν n) := by
      by_cases he : f (w l) = 1
      · have hy' : 0 < |y (w l)| := abs_pos.mpr (fun h => ht ⟨he,h⟩)
        have hk := (dyad_zero.comp hu).eventually_lt hy hy'
        exact hk.mono fun n hn hh => (not_lt_of_ge hn.le hh.2)
      · exact h₀.mono fun _ hn hh => he (hn.symm.trans hh.1)
    exact hh.mono fun _ hn => (gate_of_not hn).trans (gate_of_not ht).symm
end OrchardTriple.FiniteRank
end
end SourceTagLift
section SourceMaximal
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
variable {f y : Row d} {H : Space d} {q : ℕ → Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rooted.ListData.translate (h : ListData G B v) (J : ℕ) :
    Typical (fun t : Root (Window.Cells J) => Window.Interior J t →
      (∀ᶠ n in U, observed S.plane B.root D.markedCells (Window.centers J t n)) →
      ∃ (B' : Rooted S) (w : B'.Decoration d), Transport B B' G (Window.centers J t) ∧
        OldLimit B B' D (Window.centers J t) v w ∧ ListData G B' w ∧ Covers B B' D v w) := by
  let V : ℕ → B.Assignment d := fun _ p i => v (B.atRole p i)
  obtain ⟨M,hM,hm⟩ := h.measured.bounded
  have he := h.root.rich.good.recorded (V := V) J hM (fun _ _ _ _ => hm _ _)
  apply ((h.root.transport J).and (he.and (h.measured.recapture J))).mono
  rintro t ⟨hs,ht,hr⟩ hi hp
  obtain ⟨B',H⟩ := hs hi hp
  obtain ⟨w,hw,hw'⟩ := H.old_limit hm
  have hv := H.measured (V := V) (v := w) hw hi ht ⟨_,hM,hw'⟩
  have hc := H.cover (hr hi) (w := w) hw
  exact ⟨B',w,H,hw,⟨H.target,hv,H.old_redraw hw h.redraws,hc.spans h.spans,
    H.old_one hw h.one,H.old_slope hw h.slope⟩,hc⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rooted.Transport.old_block (h : Transport B B' G q)
    (hu : OldLimit B B' D q v w) (hb : Block D v f H) :
    Binary D (f ∘ w) ∧
    (∀ p, B'.chosen D p → ∀ i j, f (w (B'.atRole p i)) = f (w (B'.atRole p j))) ∧
    (∀ l, B'.live D l → f (w l) = 1 → w l ∈ H) := by
  have ht (p : B'.Node) (i) (hl : B'.live D (B'.atRole p i)) :=
    (rowContinuous f).continuousAt.tendsto.comp (hu p i hl)
  have he (l) (hl : B'.live D l) :
      (f (w l) = 0 ∨ f (w l) = 1) ∧ (f (w l) = 1 → w l ∈ H) := by
    let p := (B'.rep l).1
    let i := (B'.rep l).2
    have hh : B'.atRole p i = l := B'.carrier_rep l
    have hh' : B'.live D (B'.atRole p i) := hh.symm ▸ hl
    have ht' := (h.copy_live p i).mp hh'
    obtain ⟨ha,hc⟩ := bit_limit (ht p i hh') (ht'.mono fun _ hn => hb.1 _ hn)
    rw [← hh]
    refine ⟨ha,fun hf => ?_⟩
    exact (H.closed_of_finiteDimensional).mem_of_tendsto (hu p i hh')
      ((ht'.and hc).mono fun _ hn => hb.2.2.2 _ hn.1 (hn.2.trans hf))
  refine ⟨fun l hl => (he l hl).1,?_,fun l hl => (he l hl).2⟩
  intro p hp i j
  have hl := h.target.rich.good.chosen_live hp
  exact tendsto_nhds_unique_of_eventuallyEq (ht p i (hl i)) (ht p j (hl j))
    (((h.copy_chosen p).mp hp).mono fun _ hn => hb.2.1 _ hn i j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rooted.ListData.translate_tagged (h : ListData G B v) (hb : Block D v f H)
    (Q : ℕ → ℕ → Prop) (hQ : ∀ j, ∀ᶠ n in U, Q j n) (y : Row d) (J : ℕ) :
    ∃ ν : ℕ → ℕ, (∀ᶠ n in U, Q (ν n) n) ∧
      Typical (fun t : Root (Window.Cells J) => Window.Interior J t →
        (∀ᶠ n in U, observed S.plane B.root D.markedCells (Window.centers J t n)) →
        ∃ (B' : Rooted S) (w : B'.Decoration d),
          Transport B B' G (Window.centers J t) ∧
          OldLimit B B' D (Window.centers J t) v w ∧ ListData G B' w ∧
          B'.Measured D (Rooted.extended w (Tag w f y)) ∧
          ∀ i, ∀ᶠ n in U, steps v f y ν n (B.lookup (Window.centers J t n)) i =
            Tag w f y (B'.atRole B'.center i)) := by
  obtain ⟨ν,hν,hν',hc⟩ := detected v f y J Q hQ
  obtain ⟨M,_,hm⟩ := h.measured.bounded
  have hM : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  have ht := h.root.rich.good.recorded J hM (stackBound (step_bound v f y ν) hm)
  refine ⟨ν,hν',?_⟩
  apply ((h.translate J).and (hc.and ht)).mono
  rintro t ⟨ha,hc',ht'⟩ hi he
  obtain ⟨C,w,H',hw,hl,_⟩ := ha hi he
  have hu := H'.transfers_tag hν (hc' hi) hw hb
  have hh : NewLimit B C D (Window.centers J t) (steps v f y ν) (Tag w f y) :=
    fun p i hi => tendsto_const_nhds.congr' ((hu p i hi).mono fun _ hn => hn.symm)
  obtain ⟨K,hK,hk⟩ := hl.measured.bounded
  have hp : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C,w,H',hw,hl,H'.measured (stacked_limit hw hh) hi ht'
    ⟨_,hp,extendedBound (tag_bound w f y) hk⟩,?_⟩
  intro i
  filter_upwards [hu C.center i (hl.root.rich.good.chosen_live hl.root.chosen i),
    H'.copied C.center] with n hn hq
  have h₀ : C.center.val = 0 := rfl
  rw [h₀,add_zero] at hq
  rwa [hq]
end OrchardTriple.FiniteRank
end
end SourceMaximal
section SourceDiffuse
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
variable {f y : Row d} {H : Space d} {q : ℕ → Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Rooted.Transport.make_block (tr : Transport B B' G q) (hS : Setting S k)
    (hu : OldLimit B B' D q v w) (hb : Block D v f H) (hw : ListData G B' w)
    (hm : MaximalList G d) (hg : B'.Measured D (Rooted.extended w (Tag w f y)))
    {i : Fin 3} (hi : Tag w f y (B'.atRole B'.center i) = 1) :
    ∃ h : Row d, Block D w h (H ⊓ LinearMap.ker y) := by
  obtain ⟨P,T,ν,hR⟩ := regular_of_list hS hw (hw.reproduces hm)
  obtain ⟨_,hc,he⟩ := tr.old_block hu hb
  have ht : Binary D (Tag w f y) := fun l _ => tag_bits w f y l
  have hall := hR.all_or_none hS hg ht y (by
    intro p hp a b ha
    rw [tag_eq]
    have ha' := (tag_eq _ _ _ _).mp ha
    rw [hc p hp b a,ha'.1]
    simp)
  have hr (p) (hp : B'.chosen D p) :
      detTest (B'.slope ∘ B'.atRole p) (Tag w f y ∘ B'.atRole p) = 0 := by
    funext j
    rw [detTest_eq,Pi.zero_apply]
    simp only [Function.comp_apply]
    rw [hall _ hp j 0,hall _ hp 1 0]
    ring
  obtain ⟨h,hh⟩ := hm.linear hw hg hr
  refine ⟨h,?_,?_,⟨B'.center,hw.root.chosen,?_⟩,?_⟩
  · intro l hl
    rw [← hh _ hl]
    exact ht _ hl
  · intro p hp i j
    rw [← hh _ (P.good.chosen_live hp i),← hh _ (P.good.chosen_live hp j),hall _ hp i j]
  · rw [← hh _ (P.good.chosen_live hw.root.chosen 0),hall _ hw.root.chosen 0 i,hi]
  · intro l hl ha
    obtain ⟨h₁,h₂⟩ := (tag_eq w f y l).mp ((hh _ hl).trans ha)
    exact ⟨he l hl h₁,LinearMap.mem_ker.mpr h₂⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def closeMarks (D : S.Data) (v : B.Decoration d) (f y : Row d) (i : Fin 3)
    (J j n : ℕ) : Finset Index :=
  (box (0,0) (J*n)).filter fun x => observed S.plane B.root D.markedCells x ∧
    CloseZero v f y (B.atRole (B.lookup x) i) j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.diffuse (h : MinimalBlock G v f H) (hS : Setting S k)
    (hy : ¬ H ≤ LinearMap.ker y) (i : Fin 3) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in U,
      ((closeMarks D v f y i J j n).card:ℝ) < ε*(n:ℝ)^2 := by
  by_contra! hbad
  let Q (j n : ℕ) := ε*(n:ℝ)^2 ≤ ((closeMarks D v f y i J j n).card:ℝ)
  have hh (j) : ∀ᶠ n in U, Q j n := hbad j
  obtain ⟨ν,hν,hv⟩ := h.data.translate_tagged h.block Q hh y J
  let E (n) := closeMarks D v f y i J (ν n) n
  have hp : Window.Populous J E :=
    ⟨.of_forall fun _ => filter_subset _ _,ε,he,hν⟩
  obtain ⟨t,ht,hi,hx⟩ := hp.select hv
  obtain ⟨C,w,tr,hu,hw,hg,hθ⟩ := ht hi (hx.mono fun _ hn => (mem_filter.mp hn).2.1)
  have hb : Tag w f y (C.atRole C.center i) = 1 := by
    obtain ⟨n,hn,hs⟩ := (hx.and (hθ i)).exists
    exact hs.symm.trans (gate_of (mem_filter.mp hn).2.2)
  obtain ⟨z,hz⟩ := tr.make_block hS hu h.block hw h.maximal hg hb
  exact (Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr hy)).not_ge
    (h.least C w z _ hw hz)
end OrchardTriple.FiniteRank
end
end SourceDiffuse
end
section
section SourceDefects
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {ν : ℕ → ℕ}
    {k J : ℕ}
open scoped BigOperators
open Average Patches.Data
variable (Z : B.Routing) (G)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flaw_limit (i : B.Incident) (j : ℕ) (t : ℤ) :
    Tendsto (fun n => flaws G j n ((S.shift n ^ t) (B.flag i n))) U
      (𝓝 (gate (B.bad G j (Z.point i t).val))) := by
  let p := Z.point i t
  apply (gate_limit (fun n => badCells G j n (S.atIndex B.root p n))).congr'
  filter_upwards [Z.follows_zpow i t,p.property] with n hn hp
  rw [← hn]
  exact congrArg gate (propext (and_iff_right hp))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flawWeight (i : B.Incident) (j : ℕ) (t : ℤ) :=
  gate (B.bad G j (Z.point i t).val)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flaw_counts (hc : Clean G B.root) (i : B.Incident) :
    ∀ᶠ j in atTop, ∀ k : ℕ,
    (∑ t ∈ range (k+1), flawWeight G Z i j (t:ℤ)) ≤ dyad j * (k+1) ∧
    (∑ t ∈ range (k+1), flawWeight G Z i j (-(t:ℤ))) ≤ dyad j * (k+1) := by
  obtain ⟨hp,hm⟩ := hc i.1.val i.1.2 i.2
  filter_upwards [hp,hm] with j hj hj'
  intro k
  have he (f : ℕ → ℝ) (hh : (𝔼 t ∈ range (k+1), f t) ≤ dyad j) :
      ∑ t ∈ range (k+1), f t ≤ dyad j * (k+1) := by
    rw [expect_eq_sum_div_card, card_range,Nat.cast_succ,div_le_iff₀ (by positivity)] at hh
    exact hh
  constructor
  · apply he
    refine le_of_tendsto (f := fun n => shift (S.shift n) (k+1) (flaws G j n)
      (B.flag i n)) ?_ (hj (k+1))
    apply tendsto_average
    intro t
    simpa only [flawWeight, zpow_natCast] using flaw_limit G Z i j t
  · apply he
    refine le_of_tendsto (f := fun n => shift ((S.shift n)⁻¹) (k+1) (flaws G j n)
      (B.flag i n)) ?_ (hj' (k+1))
    apply tendsto_average
    intro t
    simpa only [flawWeight, zpow_neg, zpow_natCast, inv_pow] using flaw_limit G Z i j (-(t:ℤ))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem flaw_segment (hc : Clean G B.root) (i : B.Incident) :
    ∀ᶠ j in atTop, ∀ k : ℕ,
    (∑ t ∈ segment k, flawWeight G Z i j t) ≤ 2 * dyad j * (k+1) := by
  filter_upwards [flaw_counts G Z hc i] with j hj
  intro k
  let f := flawWeight G Z i j
  let X := (range (k+1)).image (fun t : ℕ => (t:ℤ))
  let Y := (range (k+1)).image (fun t : ℕ => -(t:ℤ))
  have hs : segment k ⊆ X ∪ Y := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    rcases le_total 0 t with hh|hh
    · apply mem_union_left; apply mem_image.mpr; exact ⟨t.toNat,mem_range.mpr (by omega),by omega⟩
    · apply mem_union_right; apply mem_image.mpr; exact ⟨(-t).toNat,mem_range.mpr (by omega),by omega⟩
  have nn (t) : 0 ≤ f t := gate_nonneg _
  apply (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => nn t)).trans
  have he : ∑ t ∈ X ∪ Y, f t + ∑ t ∈ X ∩ Y, f t = ∑ t ∈ X, f t + ∑ t ∈ Y, f t := sum_union_inter
  have ht := sum_nonneg (s := X ∩ Y) (fun t _ => nn t)
  have hx : ∑ t ∈ X, f t ≤ dyad j * (k+1) := by
    unfold X
    rw [sum_image (by intro a _ b _ he; simp at he; exact he)]
    exact (hj k).1
  have hy : ∑ t ∈ Y, f t ≤ dyad j * (k+1) := by
    unfold Y
    rw [sum_image (by intro a _ b _ he; simp at he; exact he)]
    exact (hj k).2
  change (∑ t ∈ X ∪ Y, f t) ≤ _
  linarith only [he,ht,hx,hy]
end OrchardTriple.FiniteRank
end
end SourceDefects
section SourceDamage
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fixed_node (ν : ℕ → ℕ) {K : ℕ} (hK : 0 < K) (p : B.Node) :
    ∀ᶠ n in atTop, p ∈ (rootView ν n).nodes B K := by
  filter_upwards [eventually_ge_atTop (reach p.val)] with n hn
  apply mem_nodes.mpr
  apply box_mono (hn.trans (Nat.le_mul_of_pos_left n hK))
  simpa only [rootView,zero_add] using reach_mem 0 p.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem fixed_inner (s : Survey P G atTop (rootView ν)) (p : B.Node) :
    ∀ᶠ n in atTop, len2 ((rootView ν n).site P p) < 1 := by
  have ht : Tendsto (fun n : ℕ => P.scaledRank 0 n p.val) atTop (𝓝 0) := by
    simpa only [Physical.scaledRank,zero_smul,Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.smul_const
        (P.A (indexReal (p.val - 0)))
  have ht' := ht.norm.eventually (gt_mem_nhds (show ‖(0:Pt)‖ < 1/4 by norm_num))
  filter_upwards [ht', fixed_node ν (by decide : 0 < 1) p,
    s.accurate 1 (1/4) (by norm_num)] with n hn hp ha
  have h : ‖(rootView ν n).site P p‖ ≤ 1/2 := by
    have hh := (norm_le_l1 _).trans (ha.site p (Or.inl (mem_nodes.mp hp)))
    exact (norm_le_norm_sub_add _ (P.scaledRank 0 n p.val)).trans
      ((add_le_add hh hn.le).trans (by norm_num))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at h
  have hx := pow_le_pow_left₀ (abs_nonneg _) h.1 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h.2 2
  rw [sq_abs] at hx hy
  unfold len2
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem damage_bound (Z : B.Routing) {w : View} {i : B.Incident}
    (hR : 0 < w.R) (hi : i.1 ∈ w.nodes B T.K) :
    ((T.damaged w (B.carrier i)).card:ℝ) ≤
      ∑ t ∈ segment (stepBound L T.K T.K * w.R), flawWeight G Z i w.j t := by
  unfold flawWeight
  rw [gate_sum]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_image_le (f := Z.point i))
  apply card_le_card
  intro p hp
  obtain ⟨hp',hh⟩ := mem_filter.mp hp
  obtain ⟨hn,hb⟩ := mem_bad.mp hp'
  obtain ⟨t,rfl⟩ := through_orbit Z hh
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨travel_box Z hR hi hn,hb⟩,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.K_pos (T : Cut P G) : 0 < T.K :=
  lt_of_lt_of_le (Nat.succ_pos _) T.big
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.damages (h : Regular T v ν) (l : B.Carrier) :
    ∀ᶠ n in atTop, ((T.damaged (rootView ν n) l).card:ℝ) ≤ T.c * n := by
  obtain ⟨Z⟩ := P.good.routing
  let i := B.rep l
  let M := stepBound L T.K T.K
  have hs : ∀ᶠ j in atTop, 2 * dyad j * ((M:ℝ)+1) ≤ T.c := by
    have ht := (dyad_zero.const_mul 2).mul_const ((M:ℝ)+1)
    rw [mul_zero,zero_mul] at ht
    exact ht.eventually (ge_mem_nhds T.density)
  filter_upwards [h.survey.late.eventually hs, h.survey.late.eventually
    (flaw_segment G Z h.list.root.clean i),fixed_node ν T.K_pos i.1,
    eventually_gt_atTop 0] with n hn hf hi hp
  have hd := damage_bound (T := T) (i := i) Z hp hi
  rw [show B.carrier i = l from B.carrier_rep l] at hd
  apply (hd.trans (hf (M*n))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n))
  rw [Nat.cast_mul,mul_assoc (2 * _),add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (by gcongr; exact_mod_cast hp)
    (mul_nonneg (by norm_num) (dyad_pos _).le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.fixed_active (h : Regular T v ν) {l : B.Carrier} (hl : B.live D l) :
    ∀ᶠ n in atTop, l ∈ (rootView ν n).active G B T.K := by
  let i := B.rep l
  filter_upwards [fixed_node ν T.K_pos i.1, h.survey.late.eventually
    (h.list.root.rich.tail i.1.val)] with n hi hn
  exact mem_active.mpr ⟨hl,i,B.carrier_rep l,hi,hn⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.fixed_keep (h : Regular T v ν) {l : B.Carrier} (hl : B.live D l) :
    ∀ᶠ n in atTop, l ∈ T.keep (rootView ν n) := by
  let i := B.rep l
  have he : B.incident l i.1 := ⟨i.2,B.carrier_rep l⟩
  filter_upwards [h.fixed_active hl, h.damages l, fixed_inner h.survey i.1] with n ha hd hi
  refine (T.mem_keep).mpr ⟨ha,?_,fun hr => hd.not_gt (T.mem_removed.mp hr).2⟩
  exact (radius2_le ((rootView ν n).site_incident P he)).trans_lt (hi.trans_le T.lower)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Regular.fixed_marks (h : Regular T v ν) {p : B.Node} (hp : B.chosen D p) :
    ∀ᶠ n in atTop, p ∈ T.marks (rootView ν n) := by
  have hk : ∀ᶠ n in atTop, ∀ i, B.atRole p i ∈ T.keep (rootView ν n) :=
    eventually_all.mpr fun i => h.fixed_keep (P.good.chosen_live hp i)
  filter_upwards [fixed_node ν T.K_pos p, fixed_inner h.survey p,hk] with n hn hi ha
  exact T.mem_marks.mpr ⟨hn,hp,(hi.le.trans T.lower).trans (le_add_of_nonneg_right
    (by unfold Sweep.margin; positivity)),ha⟩
end OrchardTriple.FiniteRank
end
end SourceDamage
section SourceKernels
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Attribute (m : ℕ) := Fin m → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def probe (c b : ℝ) (x : Pt) : ℝ := Sweep.cutoff (b⁻¹ • (x - (0,c)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem probe_cont (c b : ℝ) : Continuous (probe c b) :=
  continuous_cutoff.comp (by fun_prop)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem probe_nn (c b : ℝ) (x : Pt) : 0 ≤ probe c b x := cutoff_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem probe_off (c : ℝ) (hb : 0 < b) : Off (probe c b) (4*b + |c|) := by
  intro x hx
  apply off_cutoff
  have he : ‖((0,c):Pt)‖ = |c| := by simp [Prod.norm_def]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div,le_div_iff₀ hb]
  linarith only [norm_sub_norm_le x ((0,c):Pt),hx,he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem probe_one {c : ℝ} (hb : 0 < b) {x : Pt} (hx : ‖x - (0,c)‖ ≤ 3*b) :
    probe c b x = 1 := by
  apply cutoff_one
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div,div_le_iff₀ hb]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem probe_integral (c b : ℝ) : (∫ x, probe c b x) = b^2 * ∫ x, Sweep.cutoff x := by
  unfold probe
  rw [integral_sub_right_eq_self (fun x : Pt => Sweep.cutoff (b⁻¹ • x)) (0,c),
    Measure.integral_comp_inv_smul,show Module.finrank ℝ Pt = 2 by
      rw [Module.finrank_prod,Module.finrank_self],abs_of_nonneg (sq_nonneg _),smul_eq_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def readAt (D : S.Data) (v : B.Decoration d) (i : Fin 3)
    (g : Attribute d → ℝ) (p : B.Node) := if B.chosen D p then g (v (B.atRole p i)) else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def readingMean (D : S.Data) (v : B.Decoration d) (i : Fin 3) (g : Attribute d → ℝ) :=
  spatialMean (B.cells (readAt D v i g))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem lawAt (P : B.Physical D) (hv : P.Generic v) (i : Fin 3)
    {g : Attribute d → ℝ} (hg : Continuous g) :
    Homogeneous (B.cells (readAt D v i g)) (readingMean D v i g) := by
  obtain ⟨c,hc,_⟩ := hv.marks (fun x => g (x i).1) (by fun_prop)
  change Homogeneous (B.cells (readAt D v i g)) c at hc
  rwa [readingMean,mean_value hc.1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def UnitTest {E : Type*} [TopologicalSpace E] (g : E → ℝ) :=
  Continuous g ∧ ∀ x, 0 ≤ g x ∧ g x ≤ 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem readAt_nn (D : S.Data) (v : B.Decoration d) (i : Fin 3)
    {g : Attribute d → ℝ} (hg : UnitTest g) (p : B.Node) : 0 ≤ readAt D v i g p := by
  unfold readAt
  split
  · exact (hg.2 _).1
  · exact le_rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cells_read (D : S.Data) (v : B.Decoration d) (i : Fin 3)
    {g : Attribute d → ℝ} (hg : UnitTest g) (p : Index) :
    |B.cells (readAt D v i g) p| ≤ 1 := by
  apply cells_bound zero_le_one _ p
  intro a
  rw [abs_of_nonneg (readAt_nn D v i hg a),readAt]
  split
  · exact (hg.2 _).2
  · exact zero_le_one
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def probeSum (u : View) (P : B.Physical D) (v : B.Decoration d) (i : Fin 3)
    (g : Attribute d → ℝ) (J : ℕ) (c b : ℝ) :=
  ∑ p ∈ u.nodes B J, readAt D v i g p * probe c b (u.pos P p)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Survey.probe_limit (s : Survey P G F Y) (hv : P.Generic v) (i : Fin 3)
    {g : Attribute d → ℝ} (hg : UnitTest g) (c : ℝ) (hb : 0 < b)
    (hj : aperture P.A (4*b + |c|) ≤ J) :
    Tendsto (fun j => probeSum (Y j) P v i g J c b / ((Y j).R:ℝ)^2) F
      (𝓝 (jac P.A * readingMean D v i g * (b^2 * ∫ x, Sweep.cutoff x))) := by
  have h := s.scales.physical_limit P (cells_read D v i hg) (lawAt P hv i hg.1)
    (probe_cont c b) (probe_off c hb) hj
  simp only [node_amount,probe_integral] at h
  exact h
end OrchardTriple.FiniteRank
end
end SourceKernels
section SourceStrips
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Survey.near_center (s : Survey P G F Y) (c : ℝ) (hb : 0 < b) :
    ∀ᶠ i in F, ∀ p : B.Node, ‖(Y i).site P p - (0,c)‖ ≤ b →
      p ∈ (Y i).nodes B (aperture P.A (4*b + |c|)) ∧ probe c b ((Y i).pos P p) = 1 := by
  let M := ⌈2*(b+|c|)⌉₊
  filter_upwards [s.pos,s.accurate M b hb] with i hr ha
  intro p hp
  have he : ‖((0,c):Pt)‖ = |c| := by simp [Prod.norm_def]
  have hs : ‖(Y i).site P p‖ ≤ b + |c| :=
    (norm_le_norm_sub_add _ ((0,c):Pt)).trans (add_le_add hp he.le)
  have hl : l1 ((Y i).site P p) ≤ M :=
    (l1_le_norm _).trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans (Nat.le_ceil _))
  have hh : ‖(Y i).site P p - (Y i).pos P p‖ ≤ b :=
    (norm_le_l1 _).trans (ha.site p (.inr hl))
  rw [norm_sub_rev] at hh
  have h₁ : ‖(Y i).pos P p‖ ≤ 4*b + |c| :=
    (norm_le_norm_sub_add _ _).trans ((add_le_add hh hs).trans (by linarith))
  refine ⟨mem_nodes.mpr (scaledRank_le hr h₁),probe_one hb ?_⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hh hp).trans
    (by linarith))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def binWidth (L b t : ℝ) := (L+b+1)*t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem binWidth_pos (hL : 0 < L) (hb : 0 < b) (ht : 0 < t) : 0 < binWidth L b t :=
  mul_pos (by positivity) ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem in_bin {c : ℝ} (hb : 0 < b) (ht : 0 < t) {l : B.Carrier} {p : B.Node}
    (ho : |u.off P l-c| ≤ b*t) (hp : B.incident l p) (hx : |(u.site P p).1| ≤ t) :
    ‖u.site P p - (0,c)‖ ≤ binWidth L b t := by
  have hL := (S.patch 0).L_pos
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,max_le_iff]
  unfold binWidth
  constructor
  · exact hx.trans (le_mul_of_one_le_left ht.le (by linarith))
  rw [u.site_incident P hp,add_sub_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  exact (add_le_add (mul_le_mul (B.slope_bound _) hx (abs_nonneg _) hL.le) ho).trans
    (by linarith)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def strip (u : View) (G : Schedule D.tests) (P : B.Physical D) (v : B.Decoration d)
    (K : ℕ) (i : Fin 3) (g : Attribute d → ℝ) (c b t : ℝ) :=
  ∑ l ∈ lines u G B K i, if |u.off P l-c| ≤ b*t then g (v l) else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def testSum (u : View) (P : B.Physical D) (v : B.Decoration d)
    (i : Fin 3) (g : Attribute d → ℝ) (c z : ℝ) :=
  probeSum u P v i g (aperture P.A (4*z+|c|)) c z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Survey.strip_test (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (c b t : ℝ), 0 < b → 0 < t → t ≤ 1 → ∀ᶠ j in F,
      ∀ (i : Fin 3) (g : Attribute d → ℝ), UnitTest g →
        a₀*t*(Y j).R * strip (Y j) G P v K i g c b t ≤
          testSum (Y j) P v i g c (binWidth L b t) := by
  obtain ⟨a₀,ha₀,hsel⟩ := s.selected Z K
  refine ⟨a₀,ha₀,?_⟩
  intro c b t hb ht ht'
  let z := binWidth L b t
  let N := aperture P.A (4*z+|c|)
  filter_upwards [hsel t ht ht',s.near_center c (binWidth_pos (S.patch 0).L_pos hb ht)]
    with j hj hq
  intro i g hg
  let w := Y j
  let W := fun (p : B.Node) => readAt D v i g p * probe c z (w.pos P p)
  have hn (p) : 0 ≤ W p := mul_nonneg (readAt_nn D v i hg _) (probe_nn _ _ _)
  apply le_trans (b := ∑ l ∈ lines w G B K i, ∑ p ∈ w.through N l, W p)
  · rw [strip,mul_sum]
    apply sum_le_sum
    intro l hl
    split
    · rename_i ho
      obtain ⟨V,hV,hv⟩ := hj _ (mem_lines.mp hl).1 0 (by norm_num)
      have hd (p) (hp : p ∈ V) : p ∈ w.through N l ∧ W p = g (v l) := by
        obtain ⟨hp',hi,hx⟩ := hv _ hp
        rw [sub_zero] at hx
        obtain ⟨hp'',he⟩ := hq p (in_bin hb ht ho hi hx)
        refine ⟨mem_through.mpr ⟨hp'',hi⟩,?_⟩
        have hr : B.atRole p i = l := by
          rw [← (mem_lines.mp hl).2]
          exact B.incident_role hi
        unfold W readAt w
        rw [if_pos hp',hr,he,mul_one]
      apply (mul_le_mul_of_nonneg_right hV (hg.2 _).1).trans
      rw [← nsmul_eq_mul,← sum_const]
      exact (sum_le_sum (fun p hp => (hd p hp).2.ge)).trans
        (sum_le_sum_of_subset_of_nonneg (fun p hp => (hd p hp).1) (fun p _ _ => hn p))
    rw [mul_zero]
    exact sum_nonneg (fun p _ => hn p)
  rw [lines,sum_through w N _ i (fun _ p => W p)]
  exact sum_le_sum fun p _ => by split <;> first | exact le_rfl | exact hn p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def areaFactor (P : B.Physical D) (b : ℝ) :=
  jac P.A * (L+b+1)^2 * ∫ x, Sweep.cutoff x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem area_pos (P : B.Physical D) (hb : 0 < b) : 0 < areaFactor P b := by
  have hh : 0 < ∫ x, Sweep.cutoff x :=
    integral_pos_of_integrable_nonneg_nonzero continuous_cutoff
      (continuous_cutoff.integrable_of_hasCompactSupport off_cutoff.compact)
      cutoff_nonneg (by rw [cutoff_one (z := 0) (by simp)]; norm_num)
  exact mul_pos (mul_pos (jac_pos _) (pow_pos (add_pos (add_pos (S.patch 0).L_pos
    hb) one_pos) _)) hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Survey.strips (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (K : ℕ) (i : Fin 3) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ (I : Finset ℝ) (g : ℝ → Attribute d → ℝ), (∀ c, UnitTest (g c)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in F,
        (∑ c ∈ I, strip (Y j) G P v K i (g c) c b t) <
          (C*t*(∑ c ∈ I, readingMean D v i (g c)) + ε)*(Y j).R := by
  obtain ⟨a₀,h₀,hstrip⟩ := s.strip_test (v := v) Z K
  let C := areaFactor P b / a₀
  refine ⟨C,div_pos (area_pos P hb) h₀,?_⟩
  intro t ht ht' I g hg ε he
  let z := binWidth L b t
  let m := ∑ c ∈ I, readingMean D v i (g c)
  have hz : 0 < z := binWidth_pos (S.patch 0).L_pos hb ht
  have hlim : Tendsto (fun j => (∑ c ∈ I, testSum (Y j) P v i (g c) c z) / ((Y j).R:ℝ)^2) F
      (𝓝 (a₀*t*(C*t*m))) := by
    have hh := tendsto_finsetSum I (fun c _ => s.probe_limit hv i (hg c) c hz le_rfl)
    simp only [← sum_div,← sum_mul,← mul_sum] at hh
    unfold testSum
    convert hh using 2
    unfold C areaFactor m z binWidth
    field_simp
  have hs : ∀ᶠ j in F, ∀ c ∈ I,
      a₀*t*(Y j).R * strip (Y j) G P v K i (g c) c b t ≤
        testSum (Y j) P v i (g c) c z :=
    (eventually_all_finset I).mpr (fun c _ => (hstrip c b t hb ht ht').mono fun _ hj =>
      hj i (g c) (hg c))
  filter_upwards [s.pos,hs,hlim.eventually (gt_mem_nhds
    (show a₀*t*(C*t*m) < a₀*t*(C*t*m+ε) from
      mul_lt_mul_of_pos_left (lt_add_of_pos_right _ he) (mul_pos h₀ ht)))] with j hR hs' hh
  have hR' : 0 < ((Y j).R:ℝ) := by exact_mod_cast hR
  have h₁ := (sum_le_sum hs').trans_lt ((div_lt_iff₀ (pow_pos hR' 2)).mp hh)
  rw [← mul_sum] at h₁
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos h₀ ht) hR').le
  exact h₁.trans_eq (by unfold m; ring)
end OrchardTriple.FiniteRank
end
end SourceStrips
section SourcePartition
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem partition_attribute {a : Attribute d → ℝ} (ha : Continuous a) (R : ℝ)
    (ht : 0 < t) :
    ∃ (I : Finset ℝ) (g : ℝ → Attribute d → ℝ), (∀ c, UnitTest (g c)) ∧
      (∀ x, (∑ c ∈ I, g c x) ≤ 1) ∧ (∀ x, ‖x‖ ≤ R → (∑ c ∈ I, g c x) = 1) ∧
      ∀ c x, 0 < g c x → |a x - c| ≤ t := by
  obtain ⟨I,hI⟩ := ((isCompact_closedBall (0 : Attribute d) R).image ha).elim_finite_subcover
    (fun c : ℝ => Metric.ball c (t/2)) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos ht)⟩)
  let w (c : ℝ) (x : Attribute d) := if c ∈ I then max 0 (t - |a x - c|) else 0
  let z (x : Attribute d) := max (t/2) (∑ c ∈ I, w c x)
  let g (c : ℝ) (x : Attribute d) := w c x / z x
  have hw (c : ℝ) : Continuous (w c) := by
    unfold w
    split <;> fun_prop
  have hn (c x) : 0 ≤ w c x := by unfold w; split; exact le_max_left _ _;exact le_rfl
  have hz (x) : 0 < z x := (half_pos ht).trans_le (le_max_left _ _)
  have hc : Continuous z := by unfold z; fun_prop
  refine ⟨I,g,?_,?_,?_,?_⟩
  · intro c
    refine ⟨(hw c).div hc (fun x => (hz x).ne'),fun x =>
      ⟨div_nonneg (hn c x) (hz x).le,(div_le_one (hz x)).mpr ?_⟩⟩
    by_cases h : c ∈ I
    · exact (single_le_sum (f := fun b => w b x) (fun _ _ => hn _ _) h).trans (le_max_right _ _)
    · rw [show w c x = 0 by simp [w,h]]
      exact (hz _).le
  · intro x
    unfold g
    rw [← sum_div,div_le_one (hz x)]
    exact le_max_right _ _
  · intro x hx
    obtain ⟨c,hc'⟩ := Set.mem_iUnion.mp (hI (Set.mem_image_of_mem a
      (show x ∈ Metric.closedBall (0 : Attribute d) R by simpa using hx)))
    obtain ⟨hm,hc''⟩ := Set.mem_iUnion.mp hc'
    rw [Metric.mem_ball, Real.dist_eq] at hc''
    have hp : t/2 ≤ ∑ c ∈ I, w c x := by
      apply le_trans _ (single_le_sum (f := fun b => w b x) (fun _ _ => hn _ _) hm)
      unfold w
      rw [if_pos hm]
      exact le_max_of_le_right (by linarith)
    unfold g
    rw [← sum_div,div_eq_iff (hz x).ne',one_mul]
    exact (max_eq_right hp).symm
  intro c x h
  have hh := (div_pos_iff_of_pos_right (hz x)).mp h
  unfold w at hh
  split at hh
  · exact (sub_pos.mp ((lt_max_iff.mp hh).resolve_left (lt_irrefl _))).le
  · exact (lt_irrefl _ hh).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem reading_sum (P : B.Physical D) (hv : P.Generic v) (i : Fin 3)
    {I : Finset ℝ} {g : ℝ → Attribute d → ℝ} (hg : ∀ c, UnitTest (g c))
    (h : ∀ x, (∑ c ∈ I, g c x) ≤ 1) :
    (∑ c ∈ I, readingMean D v i (g c)) ≤ 3 := by
  have ht := tendsto_finsetSum I (fun c _ => box_limit (cells_read D v i (hg c))
    (lawAt P hv i (hg c).1).1)
  simp only [← sum_div,← mul_sum] at ht
  have hn : 4*(∑ c ∈ I, readingMean D v i (g c)) ≤ cap 1 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity),sum_comm]
    have hb := box_card_le 1 hn 0
    rw [one_mul,← mul_one ((box 0 n).card:ℝ),← nsmul_eq_mul,← sum_const] at hb
    apply le_trans _ hb
    apply sum_le_sum
    intro p _
    unfold cells
    split
    · unfold readAt
      split
      · exact h _
      · simp
    · simp
  norm_num [cap] at hn
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Survey.offset_diffuse (s : Survey P G F Y) (Z : B.Routing) (hv : P.Generic v)
    (K : ℕ) (i : Fin 3) {a₁ : Attribute d → ℝ} (ha : Continuous a₁) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in F,
      (((lines (Y j) G B K i).filter fun l =>
        |(Y j).off P l - a₁ (v l)| ≤ t).card:ℝ) < ε*(Y j).R := by
  obtain ⟨C,hC,h⟩ := s.strips Z hv K i (by norm_num : (0:ℝ) < 2)
  let t := min 1 (ε/2/(3*C))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (3*C) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨M,hM,hm⟩ := hv.bounded
  obtain ⟨I,g,hg,hi,hu,hs⟩ := partition_attribute ha M ht
  have hm' := reading_sum P hv i hg hi
  refine ⟨t,ht,?_⟩
  filter_upwards [h t ht (min_le_left _ _) I g hg (ε/2) (half_pos he)] with j hj
  apply lt_of_le_of_lt _ (hj.trans_le (mul_le_mul_of_nonneg_right
    (by nlinarith only [ht',mul_le_mul_of_nonneg_left hm' (mul_pos hC ht).le]) (Nat.cast_nonneg _)))
  unfold strip
  rw [← gate_sum,sum_comm]
  apply sum_le_sum
  intro l _
  have hn (c : ℝ) : 0 ≤ if |(Y j).off P l-c| ≤ 2*t then g c (v l) else 0 := by
    split; exact (hg c).2 _ |>.1; exact le_rfl
  by_cases hh : |(Y j).off P l - a₁ (v l)| ≤ t
  · rw [gate_of hh,← hu (v l) ((pi_norm_le_iff_of_nonneg hM.le).mpr (hm l))]
    apply sum_le_sum
    intro c _
    split
    · exact le_rfl
    rename_i h'
    apply le_of_not_gt
    intro hp
    apply h'
    exact (abs_sub_le _ (a₁ (v l)) _).trans ((add_le_add hh (hs c _ hp)).trans_eq (two_mul _).symm)
  rw [gate_of_not hh]
  exact sum_nonneg fun c _ => hn c
end OrchardTriple.FiniteRank
end
end SourcePartition
section SourceLowMass
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f y : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lowCut (f y : Row d) (j : ℕ) (x : Attribute d) :=
  max 0 (min 1 (min (f x) (2 - 2*|y x|/dyad j)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem low_unit (f y : Row d) (j : ℕ) : UnitTest (lowCut f y j) := by
  refine ⟨?_,fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  have hf := rowContinuous f
  have hy := rowContinuous y
  unfold lowCut
  fun_prop
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem low_one {j : ℕ} {x : Attribute d} (hf : f x = 1) (hy : |y x| ≤ dyad j/2) :
    lowCut f y j x = 1 := by
  have hh : 2*|y x|/dyad j ≤ 1 := (div_le_one (dyad_pos _)).mpr (by linarith)
  simp [lowCut,hf,min_eq_left (show 1 ≤ 2-2*|y x|/dyad j by linarith)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem low_read (h : MinimalBlock G v f H) (i : Fin 3) (y : Row d) (j : ℕ) (x : Index) :
    B.cells (readAt D v i (lowCut f y j)) x ≤
      gate (observed S.plane B.root D.markedCells x ∧
        CloseZero v f y (B.atRole (B.lookup x) i) j) := by
  by_cases ha : S.active (S.atIndex B.root x)
  · let p : B.Node := ⟨x,ha⟩
    have hl : B.lookup x = p := dif_pos ha
    rw [hl,show x = p.val from rfl,B.cells_node,readAt]
    split
    · rename_i hp
      let l := B.atRole p i
      by_cases hg : 0 < lowCut f y j (v l)
      · have hh : 0 < min 1 (min (f (v l)) (2 - 2*|y (v l)|/dyad j)) :=
          (lt_max_iff.mp hg).resolve_left (lt_irrefl _)
        obtain ⟨hf,hy⟩ := lt_min_iff.mp (lt_min_iff.mp hh).2
        have hf' : f (v l) = 1 :=
          (h.block.1 l (h.data.root.rich.good.chosen_live hp i)).resolve_left hf.ne'
        have hy' : |y (v l)| < dyad j := by
          have ht := (div_lt_iff₀ (dyad_pos j)).mp (sub_pos.mp hy)
          linarith only [ht]
        erw [gate_of (And.intro ((B.observed_at D.chosen p).mpr hp)
          (show CloseZero v f y l j from ⟨hf',hy'⟩))]
        exact ((low_unit f y j).2 _).2
      exact (le_of_not_gt hg).trans (gate_nonneg _)
    · exact gate_nonneg _
  rw [cells,dif_neg ha]
  exact gate_nonneg _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_gate {α : Type*} (A : α → Prop) [DecidablePred A] (X : Finset α) :
    ((X.filter A).card:ℝ) = ∑ x ∈ X, gate (A x) := by
  rw [gate_sum]
  congr 2
  ext x
  simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.low_mass (h : MinimalBlock G v f H) (hS : Setting S k)
    (P : B.Physical D) (hy : ¬ H ≤ LinearMap.ker y) (i : Fin 3) (he : 0 < ε) :
    ∃ j : ℕ, readingMean D v i (lowCut f y j) ≤ ε := by
  obtain ⟨j,hj⟩ := h.diffuse hS hy i 1 he
  have hg := low_unit f y j
  have hv := P.measured h.data.measured
  have ht := box_limit (cells_read D v i hg) (lawAt P hv i hg.1).1
  have hh : 4 * readingMean D v i (lowCut f y j) ≤ ε := by
    apply le_of_tendsto (ht.mono_left U_le)
    filter_upwards [hj,(eventually_gt_atTop 0).filter_mono U_le] with n hn hp
    unfold closeMarks at hn
    rw [one_mul,count_gate] at hn
    rw [div_le_iff₀ (by positivity)]
    exact (sum_le_sum (fun p _ => low_read h i y j p)).trans hn.le
  exact ⟨j,by linarith⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.attribute_diffuse (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G F Y) (Z : B.Routing) (hy : ¬ H ≤ LinearMap.ker y)
    (K : ℕ) (i : Fin 3) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ j in F,
      (((lines (Y j) G B K i).filter fun l =>
        f (v l) = 1 ∧ |y (v l)| ≤ t).card:ℝ) < ε*(Y j).R := by
  let b := (1+L) * Sweep.reach P.A K
  have hb : 0 < b := mul_pos (add_pos one_pos (S.patch 0).L_pos) (reach_pos _ _)
  have hv := P.measured h.data.measured
  obtain ⟨C,hC,hh⟩ := s.strips Z hv K i hb
  obtain ⟨m,hm⟩ := h.low_mass hS P hy i (show 0 < ε/2/C by positivity)
  have hc := (le_div_iff₀ hC).mp hm
  let g := lowCut f y m
  have hg := low_unit f y m
  refine ⟨dyad m/2,half_pos (dyad_pos m),?_⟩
  have hs := hh 1 one_pos le_rfl {0} (fun _ => g) (fun _ => hg) (ε/2) (half_pos he)
  filter_upwards [s.off_bound K,hs] with j hj ht
  rw [sum_singleton,sum_singleton,mul_one] at ht
  unfold g at ht
  have hmid : C * readingMean D v i (lowCut f y m) + ε / 2 ≤ ε := by linarith only [hc]
  apply lt_of_le_of_lt _ (ht.trans_le (mul_le_mul_of_nonneg_right hmid (Nat.cast_nonneg _)))
  unfold strip
  rw [count_gate]
  apply sum_le_sum
  intro l hl
  rw [sub_zero,mul_one,if_pos (hj l (mem_lines.mp hl).1)]
  by_cases ha : f (v l) = 1 ∧ |y (v l)| ≤ dyad m/2
  · rw [gate_of ha,low_one ha.1 ha.2]
  rw [gate_of_not ha]
  exact (hg.2 _).1
end OrchardTriple.FiniteRank
end
end SourceLowMass
section SourceUniformHyper
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} {X : Finset α} {x : α → E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def HyperSmall (X : Finset α) (x : α → E) (M : ℝ) :=
  ∀ y : E →ₗ[ℝ] ℝ, y ≠ 0 → ((X.filter fun l => y (x l) = 0).card:ℝ) < M
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem HyperSmall.mono {M N : ℝ} (h : HyperSmall X x M) {Z : Finset α}
    (hz : Z ⊆ X) (hm : M ≤ N) : HyperSmall Z x N :=
  fun y hy => lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hz)))
    ((h y hy).trans_le hm)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem HyperSmall.unique {M : ℝ} (h : HyperSmall X x M) {Z : Finset α}
    (hz : Z ⊆ X) (hm : M ≤ Z.card)
    {y : E →ₗ[ℝ] ℝ} (hy : ∀ l ∈ Z, y (x l) = 0) : y = 0 := by
  by_contra hn
  exact (h y hn).not_ge (hm.trans (Nat.cast_le.mpr (card_le_card
    (fun l hl => mem_filter.mpr ⟨hz hl,hy l hl⟩))))
variable [FiniteDimensional ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem uniform_hyperplane {Z : ι → Finset α} {W : ι → α → E} {M : ι → ℝ}
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in F, ∀ l ∈ Z i, ‖W i l‖ ≤ C)
    (ht : ∀ y : E →ₗ[ℝ] ℝ, y ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in F,
        (((Z i).filter fun l => |y (W i l)| ≤ t).card:ℝ) < M i) :
    ∀ᶠ i in F, HyperSmall (Z i) (W i) (M i) := by
  obtain ⟨C,hC,hb'⟩ := hb
  let S := Metric.sphere (0 : E →L[ℝ] ℝ) 1
  have hr (y : S) : (y.val : E →ₗ[ℝ] ℝ) ≠ 0 := by
    intro he
    have hh : y.val = 0 := by ext x; exact DFunLike.congr_fun he x
    have hp := y.property
    simp [S,hh] at hp
  choose t hp hh using fun y : S => ht _ (hr y)
  let A (y : S) := Metric.ball y.val (t y/C)
  obtain ⟨I,hI⟩ := (isCompact_sphere (0 : E →L[ℝ] ℝ) 1).elim_finite_subcover A
    (fun _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.mpr
      ⟨⟨y,hy⟩,Metric.mem_ball_self (div_pos (hp _) hC)⟩)
  filter_upwards [hb',(eventually_all_finset I).mpr (fun y _ => hh y)] with i hi hu
  intro y hy
  let a := LinearMap.toContinuousLinearMap y
  have ha : a ≠ 0 := fun h => hy (LinearMap.toContinuousLinearMap.map_eq_zero_iff.mp h)
  let b := ‖a‖⁻¹ • a
  have h₁ : b ∈ S := by
    rw [show S = Metric.sphere 0 1 from rfl,Metric.mem_sphere,dist_zero_right]
    rw [show b = ‖a‖⁻¹ • a from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (norm_pos_iff.mpr ha)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  obtain ⟨y',h'⟩ := Set.mem_iUnion.mp (hI h₁)
  obtain ⟨hm,hc⟩ := Set.mem_iUnion.mp h'
  have he : ‖b - y'.val‖ * C < t y' := (lt_div_iff₀ hC).mp (by
    rw [← dist_eq_norm]; exact hc)
  apply lt_of_le_of_lt _ (hu y' hm)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hl',hz⟩ := mem_filter.mp hl
  have hz' : b (W i l) = 0 := by
    change ‖a‖⁻¹ * y (W i l) = 0
    rw [hz,mul_zero]
  have hw := (b - y'.val).le_opNorm (W i l)
  rw [sub_apply,hz',zero_sub,norm_neg,Real.norm_eq_abs] at hw
  exact mem_filter.mpr ⟨hl',hw.trans ((mul_le_mul_of_nonneg_left (hi l hl')
    (norm_nonneg _)).trans he.le)⟩
end General
end OrchardTriple.FiniteRank
end
end SourceUniformHyper
section SourceMinimal
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev LiftSpace (H : Space d) := H × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def restrictAttr (H : Space d) : Attribute d →ₗ[ℝ] H :=
  (H.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr H.injective_subtype)).choose
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem restrict_coe {H : Space d} (x : H) : restrictAttr H x.val = x := by
  have he : restrictAttr H ∘ₗ H.subtype = LinearMap.id :=
    (H.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr H.injective_subtype)).choose_spec
  exact DFunLike.congr_fun he x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem attr_coe {H : Space d} {x : Attribute d} (hx : x ∈ H) :
    (restrictAttr H x).val = x :=
  congrArg Subtype.val (restrict_coe (H := H) ⟨x,hx⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def localLift (P : B.Physical D) (v : B.Decoration d) (H : Space d) (u : View)
    (l : B.Carrier) : LiftSpace H :=
  (restrictAttr H (v l),u.off P l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tagged (v : B.Decoration d) (f : Row d) (X : Finset B.Carrier) :=
  X.filter fun l => f (v l) = 1
variable {f : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem split_row (y : LiftSpace H →ₗ[ℝ] ℝ) (hy : y ≠ 0) :
    ∃ (z : Row d) (b : ℝ), (b = 0 → ¬ H ≤ LinearMap.ker z) ∧
      ∀ (x : Attribute d) (t : ℝ), y (restrictAttr H x,t) = z x + b*t := by
  let z := (y.comp (LinearMap.inl ℝ H ℝ)).comp (restrictAttr H)
  let b := y (0,1)
  have he (x : Attribute d) (t : ℝ) : y (restrictAttr H x,t) = z x + b*t := by
    rw [show (restrictAttr H x,t) = ((restrictAttr H x,0):LiftSpace H) + t • ((0,1):LiftSpace H)
      by simp,map_add,map_smul,smul_eq_mul,mul_comm t]
    rfl
  refine ⟨z,b,?_,he⟩
  intro hb hu
  apply hy
  apply LinearMap.ext
  rintro ⟨x,t⟩
  have hz : z x.val = 0 := LinearMap.mem_ker.mp (hu x.property)
  change y (x,t) = 0
  simpa only [restrict_coe,hz,hb,zero_mul,zero_add] using he x.val t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.local_role (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) (i : Fin 3) (he : 0 < ε) :
    ∀ᶠ j in F, HyperSmall (tagged v f (lines (Y j) G B K i))
      (localLift P v H (Y j)) (ε*(Y j).R) := by
  have hv := P.measured h.data.measured
  apply uniform_hyperplane
  · obtain ⟨C,hC,hc⟩ := hv.bounded
    let A := (1+L) * Sweep.reach P.A K
    refine ⟨max C A,hC.trans_le (le_max_left _ _),?_⟩
    filter_upwards [s.off_bound K] with j hj
    intro l hl
    obtain ⟨hl',hh⟩ := mem_filter.mp hl
    have hl'' := (mem_lines.mp hl').1
    have hu := h.block.2.2.2 l (mem_active.mp hl'').1 hh
    have hb : ‖restrictAttr H (v l)‖ ≤ C := by
      change ‖(restrictAttr H (v l)).val‖ ≤ C
      rw [attr_coe hu]
      exact (pi_norm_le_iff_of_nonneg hC.le).mpr (hc l)
    exact max_le_max hb ((Real.norm_eq_abs _).trans_le (hj _ hl''))
  intro y hy
  obtain ⟨z,b,hb,hyz⟩ := split_row y hy
  by_cases hz : b = 0
  · obtain ⟨t,ht,hu⟩ := h.attribute_diffuse hS s Z (hb hz) K i he
    refine ⟨t,ht,?_⟩
    filter_upwards [hu] with j hj
    apply lt_of_le_of_lt _ hj
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    obtain ⟨hl',h'⟩ := mem_filter.mp hl
    obtain ⟨hl'',hl'''⟩ := mem_filter.mp hl'
    rw [localLift,hyz,hz,zero_mul,add_zero] at h'
    exact mem_filter.mpr ⟨hl'',hl''',h'⟩
  have hc : Continuous (fun x => -z x / b) := (rowContinuous z).neg.div_const _
  obtain ⟨t,ht,hu⟩ := s.offset_diffuse Z hv K i hc he
  refine ⟨|b| * t,mul_pos (abs_pos.mpr hz) ht,?_⟩
  filter_upwards [hu] with j hj
  apply lt_of_le_of_lt _ hj
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hl',h'⟩ := mem_filter.mp hl
  rw [localLift,hyz] at h'
  refine mem_filter.mpr ⟨(mem_filter.mp hl').1,?_⟩
  rw [← mul_le_mul_iff_right₀ (abs_pos.mpr hz),← abs_mul,mul_sub,mul_div_cancel₀ _ hz,
    sub_neg_eq_add,add_comm]
  exact h'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.local_small (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ j in F, HyperSmall (tagged v f ((Y j).active G B K))
      (localLift P v H (Y j)) (ε*(Y j).R) := by
  filter_upwards [eventually_all.mpr (fun i =>
    h.local_role hS s Z K i (show 0 < ε/3 by positivity))] with j hj
  intro y hy
  let z := localLift P v H (Y j)
  let A := (Y j).active G B K
  let X := (tagged v f A).filter fun l => y (z l) = 0
  have ht (i : Fin 3) : ((roleSet B X i).card:ℝ) < ε/3*(Y j).R := by
    apply lt_of_le_of_lt _ (hj i y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    obtain ⟨h₁,h₂⟩ := mem_roleSet.mp hl
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩ := mem_filter.mp h₃
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_lines.mpr ⟨h₅,h₂⟩,h₆⟩,h₄⟩
  have hp := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)
  have hc := Sweep.role_sum X (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at hp hc
  change (X.card:ℝ) < _
  rw [hc]
  exact hp.trans_eq (by push_cast; ring)
end OrchardTriple.FiniteRank
end
end SourceMinimal
section SourceGlobalShape
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def globalLift (P : B.Physical D) (v : B.Decoration d) (H : Space d)
    (l : B.Carrier) : LiftSpace H :=
  (restrictAttr H (v l), P.offset l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def backHeight (H : Space d) (i j : Fin d) (a b c : ℝ) :
    LiftSpace H →ₗ[ℝ] LiftSpace H where
  toFun x := (x.1, x.2*c - x.1.val i * a + x.1.val j * b)
  map_add' x y := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add,Prod.fst_add,Submodule.coe_add,Pi.add_apply]
    ring
  map_smul' t x := by
    refine Prod.ext rfl ?_
    change t*x.2*c - (t*x.1.val i)*a + (t*x.1.val j)*b = t*(x.2*c - x.1.val i*a + x.1.val j*b)
    ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.back (h : MinimalBlock G v f H) (hu : 0 < P.scale u.q u.R) :
    ∃ T : LiftSpace H →ₗ[ℝ] LiftSpace H, Function.Surjective T ∧
      ∀ l, B.live D l → f (v l) = 1 →
        T (localLift P v H u l) = globalLift P v H l := by
  obtain ⟨i,hi⟩ := h.data.slope
  obtain ⟨j,hj⟩ := h.data.one
  let a := (P.origin u.q).1
  let b := (P.origin u.q).2
  let c := P.scale u.q u.R
  refine ⟨backHeight H i j a b c,?_,?_⟩
  · rintro ⟨x,t⟩
    refine ⟨(x, (t+x.val i*a-x.val j*b)/c),Prod.ext rfl ?_⟩
    change (t+x.val i*a-x.val j*b)/c*c - x.val i*a + x.val j*b = t
    rw [div_mul_cancel₀ _ hu.ne']
    ring
  intro l hl h₁
  refine Prod.ext rfl ?_
  change ((P.offset l + B.slope l * a - b)/c)*c -
    (restrictAttr H (v l)).val i*a + (restrictAttr H (v l)).val j*b = P.offset l
  rw [div_mul_cancel₀ _ hu.ne',attr_coe (h.block.2.2.2 l hl h₁),hi _ hl,hj _ hl]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.global_small (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G F Y) (Z : B.Routing) (K : ℕ) (he : 0 < ε) :
    ∀ᶠ j in F, HyperSmall (tagged v f ((Y j).active G B K)) (globalLift P v H)
      (ε*(Y j).R) := by
  filter_upwards [h.local_small hS s Z K he,s.scale] with j hj hu
  obtain ⟨A,hA,hA'⟩ := h.back hu
  intro y hy
  have hn : y.comp A ≠ 0 := by
    intro he
    apply hy
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := hA x
    exact DFunLike.congr_fun he z
  apply lt_of_le_of_lt _ (hj _ hn)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro l hl
  obtain ⟨hl',hz⟩ := mem_filter.mp hl
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hl'
  exact mem_filter.mpr ⟨hl',by rw [LinearMap.comp_apply,hA' l (mem_active.mp h₁).1 h₂,hz]⟩
end OrchardTriple.FiniteRank
end
end SourceGlobalShape
end
section
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledW (a : Site → Fin 3 → Label) (m s : Label → ℝ) (e : Site) (r : Fin 3) :=
  weight a m e r * s (a e 1) / s (a e r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scaledV (a : Site → Fin 3 → Label) (m s : Label → ℝ) (e : Site) (r : Fin 3) :=
  (1-weight a m e r) * s (a e 0) / s (a e r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem algebraic_list : ∃ f : ℕ → ℝ, ∀ r : ℝ, IsAlgebraic ℚ r ↔ ∃ k, f k = r := by
  let V := {r : ℝ | IsAlgebraic ℚ r}
  have hi : Function.Injective (fun p : Polynomial ℚ => (p.toFinsupp.coeff : ℕ →₀ ℚ)) := by
    intro p q he
    exact Polynomial.ext (fun j => Finsupp.ext_iff.mp he j)
  let : Countable (Polynomial ℚ) := hi.countable
  have hv : V.Countable := by
    refine Set.Countable.mono (s₂ := ⋃ p : Polynomial ℚ,
      {r : ℝ | r ∈ p.aroots ℝ}) ?_ (Set.countable_iUnion fun p => ?_)
    · rintro r ⟨p,hp,h⟩
      exact Set.mem_iUnion.mpr ⟨p,Polynomial.mem_aroots.mpr ⟨hp,h⟩⟩
    · exact (p.aroots ℝ).finite_toSet.countable
  obtain ⟨f,hf⟩ := hv.exists_eq_range ⟨0,algebraic_of_deriv (fun _ => by simp)⟩
  exact ⟨f,fun r => show r ∈ V ↔ r ∈ Set.range f by rw [hf]⟩
end OrchardTriple.FiniteRank
end
section SourceSlice
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Slice (A : Site → Fin 3 → Label) where
  ok : Label → Prop
  together : ∀ e i j, ok (A e i) → ok (A e j)
namespace Slice
variable (s : Slice A)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Labels := {l // s.ok l}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Marks := {e // s.ok (A e 0)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def role (e : s.Marks) (i : Fin 3) : s.Labels :=
  ⟨A e.val i,s.together e.val 0 i e.property⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def expand (g : s.Labels → ℝ) (l : Label) := if h : s.ok l then g ⟨l,h⟩ else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem on_label (g : s.Labels → ℝ) (l : s.Labels) : s.expand g l.val = g l :=
  dif_pos l.property
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem restrict_redraw {g : Label → ℝ} (hg : g ∈ redrawings A m) :
    (fun l : s.Labels => g l.val) ∈ redrawings s.role (fun l => m l.val) := by
  apply redraw_iff.mpr
  intro e
  exact redraw_iff.mp hg e.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_redraw {g : s.Labels → ℝ}
    (hg : g ∈ redrawings s.role (fun l => m l.val)) : s.expand g ∈ redrawings A m := by
  apply redraw_iff.mpr
  intro e
  by_cases h : s.ok (A e 0)
  · let z : s.Marks := ⟨e,h⟩
    rw [show s.expand g ∘ A e = g ∘ s.role z from funext (fun i => s.on_label g (s.role z i))]
    exact redraw_iff.mp hg z
  have he : s.expand g ∘ A e = 0 := funext fun i =>
    dif_neg (mt (s.together e i 0) h)
  rw [he,map_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem expand_affine {f g : s.Labels → ℝ}
    (hg : AffineSection s.role (fun e => X e.val) (fun l => m l.val) f g) :
    AffineSection A X m (s.expand f) (s.expand g) := by
  intro e
  by_cases h : s.ok (A e 0)
  · let z : s.Marks := ⟨e,h⟩
    refine Eq.trans ?_ (hg z)
    congr 1
    funext i
    exact congrArg₂ (· + ·) (s.on_label f (s.role z i))
      (congrArg (· * (X e).1) (s.on_label g (s.role z i)))
  have he (k : s.Labels → ℝ) (i) : s.expand k (A e i) = 0 :=
    dif_neg (mt (s.together e i 0) h)
  simp only [he,zero_mul,zero_add]
  exact map_zero _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem generated (hg : GeneratedOne A X m h) :
    GeneratedOne s.role (fun e => X e.val) (fun l => m l.val) (fun l => h l.val) := by
  intro f g hfg
  obtain ⟨a,ha,b,hb,c,hc,h₁,h₂⟩ := hg _ _ (s.expand_affine hfg)
  refine ⟨_,s.restrict_redraw ha,_,s.restrict_redraw hb,_,s.restrict_redraw hc,?_,?_⟩
  · funext i
    exact (s.on_label f i).symm.trans (congrFun h₁ i.val)
  funext i
  exact (s.on_label g i).symm.trans (congrFun h₂ i.val)
end Slice
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def evaluate (x : Label → E) : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (Label → ℝ) where
  toFun y l := y (x l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Realization (A : Site → Fin 3 → Label) (m : Label → ℝ) (x : Label → E) : Prop where
  span : Function.Injective (evaluate x)
  redraw : ∀ y, evaluate x y ∈ redrawings A m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def CompleteLift (A : Site → Fin 3 → Label) (m : Label → ℝ) (x : Label → E) : Prop :=
  redrawings A m ≤ (evaluate x).range
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem eval_linear {d : ℕ} {u : Label → Attribute d}
    {i : Fin d} (hi : ∀ l, u l i = 1) :
    evalOn u 1 ≤ (evaluate u).range := by
  apply Slope.linear_le
  · exact ⟨LinearMap.proj i,funext hi⟩
  · exact fun j => ⟨LinearMap.proj j,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linear_read {d : ℕ} {u : Label → Attribute d}
    {i : Fin d} (hi : ∀ l, u l i = 1) {z : Label → ℝ} (hz : z ∈ evalOn u 1) :
    ∃ y : Row d, ∀ l, y (u l) = z l := by
  obtain ⟨y,hy⟩ := eval_linear hi hz
  exact ⟨y,congrFun hy⟩
end OrchardTriple.FiniteRank
end
end SourceSlice
section SourceRefit
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
namespace Refit
variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup W] [Module ℝ W]
    {ι : Type*} {l : Filter ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem split (D : E →ₗ[ℝ] F) (J : W →ₗ[ℝ] E) (h : D.ker ≤ J.range) :
    ∃ (R : F →ₗ[ℝ] E) (Q : E →ₗ[ℝ] W), ∀ e, R (D e) + J (Q e) = e := by
  obtain ⟨R,hR⟩ := Correction.pseudoinverse D
  obtain ⟨A,hA⟩ := J.rangeRestrict.exists_rightInverse_of_surjective J.range_rangeRestrict
  have he (e) : ((LinearMap.id : E →ₗ[ℝ] E) - R.comp D) e ∈ J.range :=
    h (LinearMap.mem_ker.mpr (by
      rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,hR,sub_self]))
  refine ⟨R,A.comp (((LinearMap.id : E →ₗ[ℝ] E) - R.comp D).codRestrict J.range he),fun e => ?_⟩
  let z : J.range := ⟨_,he e⟩
  have hh : J (A z) = e - R (D e) := congrArg Subtype.val (LinearMap.congr_fun hA z)
  exact (congrArg (R (D e) + ·) hh).trans (add_sub_cancel _ _)
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_injective (A : ι → E →ₗ[ℝ] E)
    (h : ∀ x, Tendsto (fun n => A n x) l (𝓝 x)) :
    ∀ᶠ n in l, Function.Injective (A n) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hu : ∀ᶠ n in l, IsUnit (LinearMap.toContinuousLinearMap (A n)) :=
    (Correction.op_limit A h).eventually (Units.isOpen.eventually_mem isUnit_one)
  filter_upwards [hu] with n hn
  intro a b he
  let C := (A n).toContinuousLinearMap
  have hi := congrArg (fun g : E => Ring.inverse C g) he
  change (Ring.inverse C * C) a = (Ring.inverse C * C) b at hi
  rwa [Ring.inverse_mul_cancel C hn,one_apply_eq_self,one_apply_eq_self] at hi
variable [FiniteDimensional ℝ F]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem persist (D : E →ₗ[ℝ] F) (J : W →ₗ[ℝ] E) (h : D.ker ≤ J.range)
    (A : ι → E →ₗ[ℝ] F) (ha : ∀ x, Tendsto (fun n => A n x) l (𝓝 (D x)))
    (B : ι → W →ₗ[ℝ] E)
    (hb : ∀ᶠ n in l, Function.Injective (B n) ∧ (B n).range ≤ (A n).ker)
    {x : E} (hx : x ∈ D.ker) :
    ∃ z : ι → E, Tendsto z l (𝓝 x) ∧ ∀ᶠ n in l, z n ∈ (A n).ker := by
  obtain ⟨R,Q,hQ⟩ := split D J h
  let T (n) := R.comp (A n) + J.comp Q
  have hh (e) : Tendsto (fun n => T n e) l (𝓝 e) := by
    have hu := ((R.continuous_of_finiteDimensional.tendsto _).comp (ha e)).add_const (J (Q e))
    rw [hQ] at hu
    exact hu
  obtain ⟨z,hz,he⟩ := Correction.solve_near_id T hh (fun _ => x) x tendsto_const_nhds
  refine ⟨z,hz,?_⟩
  obtain ⟨y,hy⟩ := h hx
  filter_upwards [hb,he,near_injective T hh] with n hn he' hi
  have hc (w) : T n (B n w) = J (Q (B n w)) := by
    have hk : A n (B n w) = 0 := LinearMap.mem_ker.mp (hn.2 ⟨w,rfl⟩)
    simp only [T, LinearMap.add_apply,LinearMap.comp_apply,hk,map_zero,zero_add]
  have hin : Function.Injective (Q.comp (B n)) := by
    intro w w' hw
    exact hn.1 (hi ((hc w).trans ((congrArg J hw).trans (hc w').symm)))
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hin y
  have hw' : B n w = z n := hi ((hc w).trans
    ((congrArg J hw).trans (hy.trans he'.symm)))
  exact hn.2 ⟨w,hw'⟩
end Refit
end OrchardTriple.FiniteRank
end
end SourceRefit
section SourceApproach
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def constraints (A : Site → Fin 3 → Label) (m : Label → ℝ) :
    (Label → ℝ) →ₗ[ℝ] (Site → Fin 3 → ℝ) where
  toFun z e := detTest (m ∘ A e) (z ∘ A e)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' t x := funext fun e => map_smul (detTest (m ∘ A e)) t (x ∘ A e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ker_constraints : (constraints A m).ker = redrawings A m := by
  ext f
  rw [LinearMap.mem_ker,funext_iff,redraw_iff]
  rfl
variable {ι : Type*} {l : Filter ι} {u : ι → Label → ℝ} {a : Label → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem constraint_limit (A : Site → Fin 3 → Label)
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) (g : Label → ℝ) :
    Tendsto (fun n => constraints A (u n) g) l (𝓝 (constraints A m g)) := by
  apply tendsto_pi_nhds.mpr
  intro e
  apply tendsto_pi_nhds.mpr
  intro r
  exact ((((hu (A e 1)).sub (hu (A e r))).mul_const (g (A e 0))).add
    (((hu (A e r)).sub (hu (A e 0))).mul_const (g (A e 1)))).add
    (((hu (A e 0)).sub (hu (A e 1))).mul_const (g (A e r)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def whereMeet (A : Site → Fin 3 → Label) (m h : Label → ℝ) (e : Site) : ℝ × ℝ :=
  let x := (h (A e 0) - h (A e 1))/(m (A e 1) - m (A e 0))
  (x,m (A e 0)*x+h (A e 0))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem whereMeet_eq (ht : ∀ e, Function.Injective (m ∘ A e)) (hi : Incident A X m h)
    (e : Site) : whereMeet A m h e = X e := by
  have hn : m (A e 1) - m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  have he : (h (A e 0) - h (A e 1))/(m (A e 1)-m (A e 0)) = (X e).1 := by
    apply (div_eq_iff hn).mpr
    linear_combination hi e 1 - hi e 0
  unfold whereMeet
  simp only [he]
  exact Prod.ext rfl (hi e 0).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem meet_incident (ht : ∀ e, Function.Injective (m ∘ A e))
    (hh : h ∈ redrawings A m) : Incident A (whereMeet A m h) m h := by
  intro e r
  have hh' := weight_eq ht hh e r
  have hn : m (A e 1) - m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  unfold weight at hh'
  simp only [whereMeet,hh']
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem meet_limit (ht : ∀ e, Function.Injective (m ∘ A e)) (hi : Incident A X m h)
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i)))
    {z : ι → Label → ℝ} (hz : Tendsto z l (𝓝 h)) (e : Site) :
    Tendsto (fun n => whereMeet A (u n) (z n) e) l (𝓝 (X e)) := by
  have hn : m (A e 1) - m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  have h := tendsto_pi_nhds.mp hz
  have hx := ((h (A e 0)).sub (h (A e 1))).div ((hu (A e 1)).sub (hu (A e 0))) hn
  rw [← whereMeet_eq ht hi e]
  exact hx.prodMk_nhds (((hu (A e 0)).mul hx).add (h (A e 0)))
variable [FiniteDimensional ℝ E] [Fintype Site] [Fintype Label]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem CompleteLift.refit {x : Label → E} (hc : CompleteLift A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e))
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) (w : ι → Label → E)
    (hw : ∀ᶠ n in l, Realization A (u n) (w n)) :
    ∀ᶠ n in l, ∃ b ∈ redrawings A m, (∀ i, b i ≠ 0) ∧ u n * b ∈ redrawings A m := by
  have ha : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ A e) := by
    have hh : ∀ᶠ n in l, ∀ e i j, i ≠ j → u n (A e i) ≠ u n (A e j) := by
      refine eventually_all.mpr fun e => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hj : i = j
      · exact .of_forall fun _ h => (h hj).elim
      filter_upwards [((hu (A e i)).sub (hu (A e j))).eventually
        (isOpen_ne.mem_nhds (sub_ne_zero.mpr (show m (A e i) ≠ m (A e j) from (ht e).ne hj)))] with n hn
      exact fun _ => sub_ne_zero.mp hn
    exact hh.mono fun _ h e i j he => by_contra fun hn => h e i j hn he
  have hb : ∀ᶠ n in l, Function.Injective (evaluate (w n)) ∧
      (evaluate (w n)).range ≤ (constraints A (u n)).ker := by
    filter_upwards [hw] with n hn
    rw [ker_constraints]
    exact ⟨hn.span,fun _ ⟨z,hz⟩ => hz ▸ hn.redraw z⟩
  obtain ⟨z,hz,hz'⟩ := Refit.persist (constraints A m) (evaluate x)
    (by rw [ker_constraints];exact hc) (fun n => constraints A (u n))
    (constraint_limit A hu) (fun n => evaluate (w n)) hb (x := h)
    (by rw [ker_constraints];exact redraw_offset _ _ _ _ hi)
  have hy : ∀ᶠ n in l, Incident A (whereMeet A (u n) (z n)) (u n) (z n) := by
    filter_upwards [ha,hz'] with n ht' hh
    rw [ker_constraints] at hh
    exact meet_incident ht' hh
  filter_upwards [exact_projection hi hg _ u z (meet_limit ht hi hu hz) hu
    (tendsto_pi_nhds.mp hz) hy] with n hn
  obtain ⟨b,hb,hb',hv,_⟩ := hn
  exact ⟨b,hb,hb',hv⟩
end OrchardTriple.FiniteRank
end
end SourceApproach
section SourceTransition
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {u b : Label → ℝ} {x w : Label → E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem twist_redraw (hu : ∀ e, Function.Injective (u ∘ A e))
    (hb : b ∈ redrawings A m) (hh : u*b ∈ redrawings A m)
    {g : Label → ℝ} (hg : g ∈ redrawings A u) : g*b ∈ redrawings A m := by
  apply redraw_iff.mpr
  intro e
  let r := (g (A e 1)-g (A e 0))/(u (A e 1)-u (A e 0))
  let t := g (A e 0)-r*u (A e 0)
  have he : (g*b) ∘ A e = (t • b + r • (u*b)) ∘ A e := by
    funext j
    have hc := weight_eq hu hg e j
    unfold weight at hc
    simp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,t,r]
    rw [hc]
    ring
  rw [he]
  exact redraw_iff.mp (Submodule.add_mem _ (Submodule.smul_mem _ _ hb)
    (Submodule.smul_mem _ _ hh)) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def weightedRead (w : Label → E) (b : Label → ℝ) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (Label → ℝ) where
  toFun y := evaluate w y * b
  map_add' _ _ := by rw [map_add,add_mul]
  map_smul' t y := by rw [map_smul,smul_mul_assoc];rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem weightedRead_injective (hw : Function.Injective (evaluate w))
    (hb : ∀ l, b l ≠ 0) : Function.Injective (weightedRead w b) := by
  intro y z he
  apply hw
  funext l
  exact mul_right_cancel₀ (hb l) (congrFun he l)
variable [FiniteDimensional ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem same_chart (hx : Function.Injective (evaluate x)) (hw : Function.Injective (evaluate w))
    (hb : ∀ l, b l ≠ 0) (hh : (weightedRead w b).range ≤ (evaluate x).range) :
    ∃ T : E ≃ₗ[ℝ] E, ∀ i, T (x i) = b i • w i := by
  obtain ⟨L,hL⟩ := (evaluate x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hx)
  let G := L.comp (weightedRead w b)
  have hg (y) : evaluate x (G y) = weightedRead w b y := by
    obtain ⟨z,hz⟩ := hh (show weightedRead w b y ∈ (weightedRead w b).range from ⟨_,rfl⟩)
    change evaluate x (L (weightedRead w b y)) = _
    rw [← hz,show L (evaluate x z) = z from LinearMap.congr_fun hL z]
  have hi : Function.Injective G := by
    intro y z he
    exact weightedRead_injective hw hb ((hg y).symm.trans ((congrArg (evaluate x) he).trans (hg z)))
  let R := LinearEquiv.ofBijective G ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let J := Module.evalEquiv ℝ E
  let T := (J.trans R.dualMap).trans J.symm
  refine ⟨T,fun i => J.injective ?_⟩
  change J (J.symm (R.dualMap (J (x i)))) = _
  rw [J.apply_symm_apply]
  apply LinearMap.ext
  intro y
  change G y (x i) = y (b i • w i)
  rw [map_smul,smul_eq_mul,mul_comm]
  exact congrFun (hg y) i
variable [Fintype Site] [Fintype Label] {ι : Type*} {l : Filter ι}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem CompleteLift.projective (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) {u : ι → Label → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) {w : ι → Label → E}
    (hw : ∀ᶠ n in l, Realization A (u n) (w n))
    (hin : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ A e)) :
    ∀ᶠ n in l, ∃ (T : E ≃ₗ[ℝ] E) (b : Label → ℝ),
      (∀ i, b i ≠ 0) ∧ ∀ i, T (x i) = b i • w n i := by
  filter_upwards [hc.refit hi hg ht hu w hw,hw,hin] with n hn hn' hj
  obtain ⟨b,hb,hb',hb''⟩ := hn
  have hh : (weightedRead (w n) b).range ≤ (evaluate x).range := by
    rintro _ ⟨y,rfl⟩
    exact hc (twist_redraw hj hb hb'' (hn'.redraw y))
  obtain ⟨T,hT⟩ := same_chart hx.span hn'.span hb' hh
  exact ⟨T,b,hb',hT⟩
end OrchardTriple.FiniteRank
end
end SourceTransition
section SourceScalars
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
open Module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem deriv_alg (D : Gauge.Der) {z : ℝ} (hz : IsAlgebraic ℚ z) : D z = 0 := by
  have hn := (minpoly.irreducible hz.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval ℚ z)
  have he := D.map_aeval (minpoly ℚ z) z
  rw [minpoly.aeval,D.map_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hn
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem redraw_of_weights (ht : ∀ e, Function.Injective (m ∘ A e)) {z : Label → ℝ}
    (hz : ∀ e r, z (A e r) =
      (1-weight A m e r)*z (A e 0) + weight A m e r*z (A e 1)) :
    z ∈ redrawings A m := by
  apply redraw_iff.mpr
  intro e
  funext r
  rw [detTest_eq,Pi.zero_apply]
  simp only [Function.comp_apply]
  have hn : m (A e 1)-m (A e 0) ≠ 0 := sub_ne_zero.mpr ((ht e).ne (by decide))
  rw [hz e r]
  unfold weight
  field_simp
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Calibrated (A : Site → Fin 3 → Label) (m s : Label → ℝ) :=
  (∀ i, s i ≠ 0) ∧ ∀ e r, IsAlgebraic ℚ (scaledV A m s e r) ∧
    IsAlgebraic ℚ (scaledW A m s e r)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Calibrated.deriv {s : Label → ℝ} (hs : Calibrated A m s)
    (ht : ∀ e, Function.Injective (m ∘ A e)) (D : Gauge.Der)
    {g : Label → ℝ} (hg : g ∈ redrawings A m) :
    (fun i => s i * D (g i / s i)) ∈ redrawings A m := by
  apply redraw_of_weights ht
  intro e r
  have he : g (A e r) / s (A e r) =
      scaledV A m s e r * (g (A e 0) / s (A e 0)) +
      scaledW A m s e r * (g (A e 1) / s (A e 1)) := by
    rw [weight_eq ht hg e r,scaledV,scaledW]
    have hn := hs.1
    field_simp [hn]
    ring
  obtain ⟨hl,hr⟩ := hs.2 e r
  rw [he,map_add,D.leibniz,D.leibniz,deriv_alg D hl,deriv_alg D hr,smul_zero,smul_zero, add_zero,add_zero,smul_eq_mul,smul_eq_mul,scaledV,scaledW]
  have hn := hs.1
  field_simp [hn]
variable {x : Label → E} {s : Label → ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem span_of_injective (hx : Function.Injective (evaluate x)) :
    Submodule.span ℝ (Set.range x) = ⊤ := by
  by_contra hn
  obtain ⟨y,hy,hz⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  apply hy
  exact hx (funext fun i => LinearMap.mem_ker.mp (hz (Submodule.subset_span
    (Set.mem_range_self i))))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem basis_in_range [FiniteDimensional ℝ E] (hx : Function.Injective (evaluate x)) :
    ∃ B : Basis (Fin (finrank ℝ E)) ℝ E, ∀ i, ∃ l, B i = x l := by
  obtain ⟨T,ht,he,hi⟩ := exists_linearIndependent ℝ (Set.range x)
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : T → E)) := by
    rw [Subtype.range_coe,he,span_of_injective hx]
  let B := Basis.mk hi hs
  let e := B.indexEquiv (finBasis ℝ E)
  refine ⟨B.reindex e,fun i => ?_⟩
  rw [Basis.reindex_apply]
  obtain ⟨l,hl⟩ := ht (e.symm i).property
  exact ⟨l,(Basis.mk_apply hi hs _).trans hl.symm⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem span_rescaled (hx : Function.Injective (evaluate x)) (hs : ∀ i, s i ≠ 0) :
    Function.Injective (evaluate fun i => s i • x i) := by
  intro y z he
  apply hx
  funext i
  have hh : y (s i • x i) = z (s i • x i) := congrFun he i
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ (hs i) hh
variable [FiniteDimensional ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem CompleteLift.algebraic (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∃ (C : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ)) (s : Label → ℝ),
      (∀ i, s i ≠ 0) ∧ ∀ l i, IsAlgebraic ℚ (C (s l • x l) i) := by
  obtain ⟨s,hs,hh⟩ := algebraic_weights hi hg ht
  have hs' (l) := inv_ne_zero (hs l)
  have hc' : Calibrated A m s := ⟨hs,hh⟩
  obtain ⟨B,hB⟩ := basis_in_range (span_rescaled hx.span hs')
  refine ⟨B.equivFun,_,hs',fun l i => ?_⟩
  let g := evaluate x (B.coord i)
  have he (j) : B.equivFun ((s j)⁻¹ • x j) i = g j / s j := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rfl
  rw [he]
  apply algebraic_of_deriv
  intro D
  obtain ⟨y,hy⟩ := hc (hc'.deriv ht D (hx.redraw (B.coord i)))
  have hy' (j) : y (x j) = s j * D (g j / s j) := congrFun hy j
  have hz : y = 0 := by
    apply B.ext
    intro j
    obtain ⟨a,ha⟩ := hB j
    change y (B j) = 0
    rw [ha,map_smul,hy',← he,← ha,B.equivFun_self]
    split <;> simp
  have h₀ := hy' l
  rw [hz,LinearMap.zero_apply] at h₀
  exact (mul_eq_zero.mp h₀.symm).resolve_left (hs l)
end OrchardTriple.FiniteRank
end
end SourceScalars
section SourceTemplate
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
variable {Site Label : Type*} {A : Site → Fin 3 → Label} {X : Site → ℝ × ℝ}
    {m h : Label → ℝ} {E : Type*} [AddCommGroup E] [Module ℝ E]
open Module
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev TabCoord (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  Fin (finrank ℝ E) → ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Uses (U : Finset ℝ) (C : E ≃ₗ[ℝ] TabCoord E) (x : E) :=
  ∃ t : ℝ, t ≠ 0 ∧ ∀ i, C (t • x) i ∈ U
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def HasTable (U : Finset ℝ) (x : Label → E) (Z : Finset Label) :=
  ∃ C : E ≃ₗ[ℝ] TabCoord E, ∀ l ∈ Z, Uses U C (x l)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem HasTable.mono {U V : Finset ℝ} {x : Label → E} {Z Y : Finset Label}
    (h : HasTable U x Z) (hu : U ⊆ V) (hy : Y ⊆ Z) : HasTable V x Y := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun l hl => ?_⟩
  obtain ⟨t,ht,he⟩ := hC _ (hy hl)
  exact ⟨t,ht,fun i => hu (he i)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem HasTable.image {U : Finset ℝ} {α : Type*} {x : Label → E} {Z : Finset Label}
    (h : HasTable U x Z) (f : Label → α) (y : α → E)
    (hy : ∀ l ∈ Z, x l = y (f l)) : HasTable U y (Z.image f) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  intro i hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  rw [← hy l hl]
  exact hC l hl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem HasTable.transfer {U : Finset ℝ} {x y : Label → E} {Z : Finset Label}
    (h : HasTable U x Z) (T : E ≃ₗ[ℝ] E) (b : Label → ℝ)
    (hb : ∀ i, b i ≠ 0) (he : ∀ i, T (x i) = b i • y i) : HasTable U y Z := by
  obtain ⟨C,hC⟩ := h
  refine ⟨T.symm.trans C,fun i hi => ?_⟩
  obtain ⟨t,ht,hu⟩ := hC i hi
  refine ⟨t*b i,mul_ne_zero ht (hb _),fun j => ?_⟩
  rw [mul_smul,← he i,← map_smul,LinearEquiv.trans_apply,T.symm_apply_apply]
  exact hu j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def algebraicTable (n : ℕ) := (range n).image algebraic_list.choose
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem algebraicTable_alg (n : ℕ) (u : ℝ) (hu : u ∈ algebraicTable n) :
    IsAlgebraic ℚ u := by
  obtain ⟨k,_,rfl⟩ := mem_image.mp hu
  exact (algebraic_list.choose_spec _).mpr ⟨k,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem tables_mono : Monotone algebraicTable :=
  fun _ _ h => image_mono _ (range_mono h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem alg_eventually {u : ℝ} (h : IsAlgebraic ℚ u) :
    ∀ᶠ n in atTop, u ∈ algebraicTable n := by
  obtain ⟨k,hk⟩ := (algebraic_list.choose_spec u).mp h
  filter_upwards [eventually_gt_atTop k] with n hn
  exact mem_image.mpr ⟨k,mem_range.mpr hn,hk⟩
variable [FiniteDimensional ℝ E] [Fintype Label] {x : Label → E}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem CompleteLift.tables (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) :
    ∀ᶠ n in atTop, HasTable (algebraicTable n) x univ := by
  obtain ⟨C,s,hs,hh⟩ := hc.algebraic hx hi hg ht
  filter_upwards [eventually_all.mpr (fun l =>
    eventually_all.mpr (fun i => alg_eventually (hh l i)))] with n hn
  exact ⟨C,fun l _ => ⟨s l,hs l,hn l⟩⟩
variable [Fintype Site]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem CompleteLift.moving_tables {ι : Type*} {l : Filter ι}
    (hc : CompleteLift A m x) (hx : Realization A m x)
    (hi : Incident A X m h) (hg : GeneratedOne A X m h)
    (ht : ∀ e, Function.Injective (m ∘ A e)) {u : ι → Label → ℝ}
    (hu : ∀ i, Tendsto (fun n => u n i) l (𝓝 (m i))) {w : ι → Label → E}
    (hw : ∀ᶠ n in l, Realization A (u n) (w n))
    (hin : ∀ᶠ n in l, ∀ e, Function.Injective (u n ∘ A e))
    {j : ι → ℕ} (hj : Tendsto j l atTop) :
    ∀ᶠ n in l, HasTable (algebraicTable (j n)) (w n) univ := by
  filter_upwards [hc.projective hx hi hg ht hu hw hin,
    hj.eventually (hc.tables hx hi hg ht)] with n hn hj'
  obtain ⟨T,b,hb,he⟩ := hn
  exact hj'.transfer T b hb he
end OrchardTriple.FiniteRank
end
end SourceTemplate
section SourceSpread
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.group_large (h : T.Rigid u v) (E : ↥(T.keep u) → Prop)
    (hu : ∀ p i j, E (T.role u p i) → E (T.role u p j)) {l : T.keep u} (hl : E l) :
    T.c / 2 * u.R ≤ ((univ.filter E).card:ℝ) := by
  let A := T.role u
  let F (i j) := univ.filter fun p => Section.carries A i p ∧ Section.carries A j p
  let Z := (univ.filter E).erase l
  let Q := univ.filter fun p => Section.carries A l p
  have hh : T.c * u.R ≤ (Q.card:ℝ) := by
    apply (h.good.rich l (Section.foot _ _) (by
      rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) T.length.le)).trans
    apply Nat.cast_le.mpr
    exact card_le_card fun _ hp => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2.1⟩
  have hs : Q ⊆ Z.biUnion (F l) := by
    intro p hp
    obtain ⟨r,hr⟩ := (mem_filter.mp hp).2
    obtain ⟨s,hs⟩ := exists_ne r
    have hn : A p s ≠ l := fun he => hs (h.frame.transverse p
      (congrArg (T.m u) (he.trans hr.symm)))
    exact mem_biUnion.mpr ⟨A p s,mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,
      hu _ r _ ((congrArg E hr).mpr hl)⟩⟩,mem_filter.mpr ⟨mem_univ _,⟨r,hr⟩,s,rfl⟩⟩
  have ht : Q.card ≤ (univ.filter E).card * 2 := by
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    have hp : (∑ j ∈ Z, (F l j).card) ≤ ∑ _j ∈ Z, 2 :=
      sum_le_sum fun j hj => h.good.pairs l j (mem_erase.mp hj).1.symm
    rw [sum_const,smul_eq_mul] at hp
    exact hp.trans (Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _)))
  have ht' := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at ht'
  linarith only [hh,ht']
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Block.slice (h : Block D v f H) (T : Cut P G) (u : View) : Slice (T.role u) where
  ok l := f (v l.val) = 1
  together p i j hi :=
    (h.2.1 _ (T.mem_marks.mp p.property).2.1 j i).trans hi
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def chartLift (T : Cut P G) (u : View) (h : Block D v f H)
    (l : (h.slice T u).Labels) := localLift P v H u l.val.val
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SmallWindow (T : Cut P G) (u : View) (v : B.Decoration d) (f : Row d) (H : Space d) :=
  HyperSmall (tagged v f (u.active G B T.K)) (localLift P v H u) (T.c/2*u.R)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.force_row (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (E : ↥(T.keep u) → Prop) (hu : ∀ p i j, E (T.role u p i) → E (T.role u p j))
    {l : T.keep u} (hl : E l) {y : LiftSpace H →ₗ[ℝ] ℝ}
    (hy : ∀ j, E j → f (v j.val) = 1 ∧ y (localLift P v H u j.val) = 0) : y = 0 := by
  by_contra hn
  apply (hs y hn).not_ge
  apply (group_large h E hu hl).trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro j hj
  obtain ⟨hf,h₁⟩ := hy _ (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(T.mem_keep.mp j.property).1,hf⟩,h₁⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.span_lift (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (hne : Nonempty (hb.slice T u).Labels) :
    Function.Injective (evaluate (chartLift T u hb)) := by
  obtain ⟨l⟩ := hne
  intro a b he
  apply sub_eq_zero.mp
  apply force_row h hs (hb.slice T u).ok (hb.slice T u).together l.property
  intro j hj
  refine ⟨hj,sub_eq_zero.mpr ?_⟩
  exact congrFun he ⟨j,hj⟩
end OrchardTriple.FiniteRank
end
end SourceSpread
section SourceCompleteLift
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def liftRow (H : Space d) (a : Row d) (t : ℝ) : LiftSpace H →ₗ[ℝ] ℝ :=
  (a.comp H.subtype).comp (LinearMap.fst ℝ H ℝ) + t • LinearMap.snd ℝ H ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem liftRow_apply {l : B.Carrier} (hv : v l ∈ H) (u : View) (P : B.Physical D)
    (a : Row d) (t : ℝ) :
    liftRow H a t (localLift P v H u l) = a (v l) + t * u.off P l := by
  change a (restrictAttr H (v l)).val + t * u.off P l = _
  rw [attr_coe hv]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.constant_row (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (z : Row d)
    (hz : ∀ p : T.marks u, ∀ i j, z (v (B.atRole p.val i)) = z (v (B.atRole p.val j)))
    (hne : Nonempty (hb.slice T u).Labels) :
    ∃ t : ℝ, ∀ l : (hb.slice T u).Labels, z (v l.val.val) = t := by
  obtain ⟨l⟩ := hne
  let t := z (v l.val.val)
  let E := fun x : T.keep u => f (v x.val) = 1 ∧ z (v x.val) = t
  have he (p : T.marks u) (i j) (hi : E (T.role u p i)) : E (T.role u p j) :=
    ⟨(hb.slice T u).together p i j hi.1,(hz p j i).trans hi.2⟩
  let y := liftRow H (z - t • f) 0
  have hy : y = 0 := by
    apply force_row h hs E he (l := l.val) ⟨l.property,rfl⟩
    intro x hx
    refine ⟨hx.1,?_⟩
    rw [show y = _ from rfl,liftRow_apply (hb.2.2.2 _ (T.live x.property) hx.1),
      LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hx.2,hx.1,mul_one,sub_self,
      zero_mul,add_zero]
  refine ⟨t,fun x => ?_⟩
  have hh : liftRow H (z - t • f) 0 (localLift P v H u x.val.val) = 0 :=
    DFunLike.congr_fun hy _
  have hx : f (v x.val.val) = 1 := x.property
  rw [liftRow_apply (hb.2.2.2 _ (T.live x.val.property) hx),LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,hx,mul_one,zero_mul,add_zero] at hh
  exact sub_eq_zero.mp hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.complete_lift (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (hd : ListData G B v) (hne : Nonempty (hb.slice T u).Labels) :
    CompleteLift (hb.slice T u).role (fun l => T.m u l.val) (chartLift T u hb) := by
  let s := hb.slice T u
  intro g hg
  have hg' := s.expand_redraw (m := T.m u) hg
  obtain ⟨a,b,ha,hb',hc,he⟩ := h.frame.generate_zero h.constant hg'
  obtain ⟨i,hi⟩ := hd.one
  have h₁ (x : T.keep u) : T.feat u v x i = 1 := hi _ (T.live x.property)
  obtain ⟨y,hy⟩ := linear_read h₁ ha
  obtain ⟨z,hz⟩ := linear_read h₁ hb'
  have hz' (p : T.marks u) (i j) :
      z (v (B.atRole p.val i)) = z (v (B.atRole p.val j)) := by
    obtain ⟨t,ht⟩ := hc p
    exact (hz (T.role u p i)).trans ((ht i).trans ((ht j).symm.trans (hz (T.role u p j)).symm))
  obtain ⟨t,ht⟩ := Cut.constant_row h hs hb z hz' hne
  refine ⟨liftRow H y t,?_⟩
  funext l
  have hu := hb.2.2.2 _ (T.live l.val.property) l.property
  change liftRow H y t (localLift P v H u l.val.val) = g l
  rw [liftRow_apply hu,← s.on_label g l,he,Pi.add_apply,Pi.mul_apply,
    ← hy l.val,← hz l.val,mul_comm (T.h u l.val)]
  exact congrArg (fun b => y (v l.val.val) + b * u.off P l.val.val) (ht l).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem read_lift {Site Label : Type*} {A : Site → Fin 3 → Label}
    (h : B.Redraws D v) (H : Space d) (ι : Label → B.Carrier) (b : Label → ℝ)
    (hb : b ∈ redrawings A (B.slope ∘ ι))
    (hf : ∀ e, ∃ p, B.chosen D p ∧ ∀ i, ι (A e i) = B.atRole p i)
    (y : LiftSpace H →ₗ[ℝ] ℝ) :
    evaluate (fun l => (restrictAttr H (v (ι l)), b l)) y ∈ redrawings A (B.slope ∘ ι) := by
  by_cases hz : y = 0
  · rw [hz,map_zero]
    exact Submodule.zero_mem _
  obtain ⟨z,t,_,he⟩ := split_row y hz
  have hv : (fun l => z (v (ι l))) ∈ redrawings A (B.slope ∘ ι) := by
    apply redraw_iff.mpr
    intro e
    obtain ⟨p,hp,ha⟩ := hf e
    simp only [Function.comp_def,ha]
    exact row_redraw h z p hp
  rw [show evaluate (fun l => (restrictAttr H (v (ι l)), b l)) y =
    (fun l => z (v (ι l))) + t • b from funext fun _ => he _ _]
  exact Submodule.add_mem _ hv (Submodule.smul_mem _ _ hb)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Sweep.Cut.realization (h : T.Rigid u v) (hs : SmallWindow T u v f H)
    (hb : Block D v f H) (hd : ListData G B v) (hne : Nonempty (hb.slice T u).Labels) :
    Realization (hb.slice T u).role (fun l => T.m u l.val) (chartLift T u hb) := by
  let s := hb.slice T u
  refine ⟨span_lift h hs hb hne,?_⟩
  have ho := s.restrict_redraw (redraw_offset _ _ _ _ (T.incident u))
  exact read_lift hd.redraws H (fun l : s.Labels => l.val.val) (fun l => T.h u l.val)
    (A := s.role) ho (fun e => ⟨e.val.val,(T.mem_marks.mp e.val.property).2.1,fun _ => rfl⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem global_redraw {Site Label : Type*} {A : Site → Fin 3 → Label}
    (h : B.Redraws D v) (P : B.Physical D) (H : Space d) (ι : Label → B.Carrier)
    (hf : ∀ e, ∃ p, B.chosen D p ∧ ∀ i, ι (A e i) = B.atRole p i)
    (y : LiftSpace H →ₗ[ℝ] ℝ) :
    evaluate (globalLift P v H ∘ ι) y ∈ redrawings A (B.slope ∘ ι) := by
  apply read_lift h H ι (P.offset ∘ ι) _ hf y
  apply redraw_iff.mpr
  intro e
  obtain ⟨p,hp,ha⟩ := hf e
  simp only [Function.comp_def,ha]
  exact redraw_iff.mp (redraw_offset _ _ _ _ P.incident) p
end OrchardTriple.FiniteRank
end
end SourceCompleteLift
section SourceRecenter
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {q : ℕ → Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def neighborhood (D : S.Data) (v : B.Decoration d) (f : Row d) (p : Index) (t : ℕ) :=
  tagged v f ((((⟨p,t,0⟩ : View).nodes B 1).biUnion fun z =>
    univ.image (B.atRole z)).filter (B.live D))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem mem_neighborhood {p : Index} {t : ℕ} {l : B.Carrier} :
    l ∈ neighborhood D v f p t ↔ (∃ z : B.Node, z.val ∈ box p t ∧ B.incident l z) ∧
      B.live D l ∧ f (v l) = 1 := by
  simp only [neighborhood,tagged,mem_filter,mem_biUnion,mem_nodes,one_mul,mem_image,mem_univ,
    true_and,incident,and_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem near_subset {p p' : Index} {t z : ℕ} (h : box p t ⊆ box p' z) :
    neighborhood D v f p t ⊆ neighborhood D v f p' z := by
  intro l hl
  obtain ⟨⟨x,hx,he⟩,hl',hf⟩ := mem_neighborhood.mp hl
  exact mem_neighborhood.mpr ⟨⟨x,h hx,he⟩,hl',hf⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem active_subset (u : View) (G : Schedule D.tests) (K : ℕ) :
    tagged v f (u.active G B K) ⊆ neighborhood D v f u.q (K*u.R) := by
  intro l hl
  obtain ⟨hl',hh⟩ := mem_filter.mp hl
  obtain ⟨ha,i,hi,hx,_⟩ := mem_active.mp hl'
  exact mem_neighborhood.mpr ⟨⟨i.1,mem_nodes.mp hx,i.2,hi⟩,ha,hh⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def copyLabel (B : Rooted S) (B' : Rooted S) (q : ℕ → Index) (n : ℕ)
    (l : B'.Carrier) :=
  B.atRole (B.copyNode q (B'.rep l).1 n) (B'.rep l).2
namespace Rooted.Transport
variable (tr : Transport B B' G q)
include tr
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem copy_at (p : B'.Node) (i : Fin 3) :
    ∀ᶠ n in U, copyLabel B B' q n (B'.atRole p i) = B.atRole (B.copyNode q p n) i :=
  tr.copy_carrier (p := (B'.rep (B'.atRole p i)).1)
    (i := (B'.rep (B'.atRole p i)).2) (B'.carrier_rep _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem slope_limit (l : B'.Carrier) :
    Tendsto (fun n => B.slope (copyLabel B B' q n l)) U (𝓝 (B'.slope l)) := by
  have he : B'.atRole (B'.rep l).1 (B'.rep l).2 = l := B'.carrier_rep _
  have ht := tr.copy_slope (B'.rep l).1 (B'.rep l).2
  rw [he] at ht
  exact ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem copy_bit (hu : OldLimit B B' D q v w) (hb : Block D v f H)
    (p : B'.Node) (i : Fin 3) (hl : B'.live D (B'.atRole p i)) :
    ∀ᶠ n in U, f (v (B.atRole (B.copyNode q p n) i)) = f (w (B'.atRole p i)) :=
  (bit_limit (((rowContinuous f).tendsto _).comp (hu p i hl))
    (((tr.copy_live p i).mp hl).mono fun _ hn => hb.1 _ hn)).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem inherit (hu : OldLimit B B' D q v w) (h : MinimalBlock G v f H)
    (hw : ListData G B' w) (hz : ∀ᶠ n in U, f (v (B.atRole (B.lookup (q n)) 0)) = 1) :
    MinimalBlock G w f H := by
  obtain ⟨h₁,h₂,h₃⟩ := tr.old_block hu h.block
  have hl := tr.target.rich.good.chosen_live tr.target.chosen 0
  obtain ⟨n,hf,he,hc⟩ := (hz.and ((tr.copy_bit hu h.block B'.center 0 hl).and
    (tr.copied B'.center))).exists
  change B.lookup (q n + 0) = _ at hc
  rw [add_zero] at hc
  rw [hc,he] at hf
  exact ⟨hw,h.maximal,⟨h₁,h₂,⟨B'.center,tr.target.chosen,hf⟩,h₃⟩,h.least⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem match_one (hu : OldLimit B B' D q v w) (hb : Block D v f H) (x : Index)
    (i : Fin 3) :
    ∀ᶠ n in U, ∀ z : B.Node, z.val = q n + x → B.live D (B.atRole z i) →
      f (v (B.atRole z i)) = 1 → ∃ p : B'.Node, p.val = x ∧ B'.live D (B'.atRole p i) ∧
        f (w (B'.atRole p i)) = 1 ∧ copyLabel B B' q n (B'.atRole p i) = B.atRole z i := by
  by_cases hx : S.active (S.atIndex B'.root x)
  · let p : B'.Node := ⟨x,hx⟩
    by_cases hl : B'.live D (B'.atRole p i)
    · filter_upwards [tr.copy p,tr.copy_bit hu hb p i hl,tr.copy_at p i] with n hn he hc
      intro z hz h₁ h₂
      have hh : z = B.copyNode q p n := Subtype.ext (hz.trans hn.symm)
      subst z
      exact ⟨p,rfl,hl,he.symm.trans h₂,hc⟩
    have hh := Ultrafilter.eventually_not.mpr (mt (tr.copy_live p i).mpr hl)
    filter_upwards [tr.copy p,hh] with n hn he
    intro z hz h₁
    have heq : z = B.copyNode q p n := Subtype.ext (hz.trans hn.symm)
    exact (he (heq ▸ h₁)).elim
  filter_upwards [tr.inactive hx] with n hn
  intro z hz
  exact (hn (hz ▸ z.2)).elim
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cover_neighborhood (hu : OldLimit B B' D q v w) (hb : Block D v f H)
    (t : ℕ) :
    ∀ᶠ n in U, neighborhood D v f (q n) t ⊆
      (neighborhood D w f 0 t).image (copyLabel B B' q n) := by
  filter_upwards [(eventually_all_finset (box 0 t)).mpr (fun x _ =>
    eventually_all.mpr (fun i => tr.match_one hu hb x i))] with n hn
  intro l hl
  obtain ⟨⟨z,hz,i,rfl⟩,hl',hf⟩ := mem_neighborhood.mp hl
  have hx : z.val - q n ∈ box 0 t := by
    rw [mem_box] at hz ⊢
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero]
    omega
  obtain ⟨p,hp,h₁,h₂,h₃⟩ := hn _ hx i z (add_sub_cancel _ _).symm hl' hf
  exact mem_image.mpr ⟨_,mem_neighborhood.mpr ⟨⟨p,hp.symm ▸ hx,i,rfl⟩,h₁,h₂⟩,h₃⟩
end Rooted.Transport
end OrchardTriple.FiniteRank
end
end SourceRecenter
end
section
section SourceRetarget
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
section General
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {α β : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def SpansOn (X : Finset α) (x : α → E) :=
  ∀ y : E →ₗ[ℝ] ℝ, (∀ l ∈ X, y (x l) = 0) → y = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem SpansOn.mono {X Z : Finset α} {x : α → E} (h : SpansOn X x)
    (hx : X ⊆ Z) : SpansOn Z x :=
  fun y hy => h y fun l hl => hy l (hx hl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem SpansOn.inj  {X : Finset α} {x : α → E} (h : SpansOn X x)
    {g : β → α} (hu : ∀ i ∈ X, ∃ l, g l = i) : Function.Injective (evaluate (x ∘ g)) := by
  intro a b he
  apply sub_eq_zero.mp
  apply h
  intro i hi
  obtain ⟨l,rfl⟩ := hu i hi
  exact sub_eq_zero.mpr (congrFun he l)
end General
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem HyperSmall.spans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} {X : Finset α} {x : α → E} (h : HyperSmall X x t) (hx : t ≤ X.card) :
    SpansOn X x := fun _ hz => h.unique (Subset.refl _) hx hz
variable {f : Row d} {H : Space d} {q : ℕ → Index}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.finite_core (h : MinimalBlock G v f H) (hS : Setting S k)
    (g : Regular T v ν) (t : ℕ) :
    ∃ n : ℕ, let u := rootView ν n
      T.Rigid u v ∧ SmallWindow T u v f H ∧ Nonempty (h.block.slice T u).Labels ∧
        ∀ l ∈ neighborhood D v f 0 t, l ∈ T.keep u := by
  obtain ⟨Z⟩ := P.good.routing
  obtain ⟨p,hp,hf⟩ := h.block.2.2.1
  have hh : ∀ᶠ n in atTop, ∀ l ∈ neighborhood D v f 0 t, l ∈ T.keep (rootView ν n) :=
    (eventually_all_finset _).mpr fun _ hl => g.fixed_keep (mem_neighborhood.mp hl).2.1
  have hs := h.local_small hS g.survey Z T.K (half_pos T.density)
  obtain ⟨n,hn,hs',hl,hh'⟩ := (g.rigid.and
    ((hs.and ((g.fixed_keep (P.good.chosen_live hp 0)).and hh)).filter_mono U_le)).exists
  exact ⟨n,hn,hs',⟨⟨⟨_,hl⟩,hf⟩⟩,hh'⟩
namespace Rooted.Transport
variable {P' : B'.Physical D} {T' : Cut P' G} (tr : Transport B B' G q)
    {j : ℕ → ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def transfer (B : Rooted S) (q : ℕ → Index) (s : Slice (T'.role u))
    (n : ℕ) (l : s.Labels) :=
  copyLabel B B' q n l.val.val
include tr
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem transfer_rows (s : Slice (T'.role u)) :
    ∀ᶠ n in U, ∀ e : s.Marks, ∃ p, B.chosen D p ∧
      ∀ i, transfer B q s n (s.role e i) = B.atRole p i := by
  apply eventually_all.mpr
  intro e
  let p := e.val.val
  have he : B'.chosen D p := (T'.mem_marks.mp e.val.property).2.1
  filter_upwards [(tr.copy_chosen p).mp he,eventually_all.mpr (tr.copy_at p)] with n hn hi
  exact ⟨_,hn,hi⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 300000 in
theorem move_table (P : B.Physical D) (hv : B.Redraws D v) (hw : MinimalBlock G w f H)
    (hr : T'.Rigid u w) (hs : SmallWindow T' u w f H)
    (he : Nonempty (hw.block.slice T' u).Labels)
    {Z : ℕ → Finset B.Carrier} (hZ : ∀ᶠ n in U,
      ∀ i ∈ Z n, ∃ l, transfer B q (hw.block.slice T' u) n l = i)
    (hz : ∀ᶠ n in U, SpansOn (Z n) (globalLift P v H)) (hj : Tendsto j U atTop) :
    ∀ᶠ n in U, HasTable (algebraicTable (j n)) (globalLift P v H) (Z n) := by
  let s := hw.block.slice T' u
  let X := fun e : s.Marks => T'.X u e.val
  let m := fun l : s.Labels => T'.m u l.val
  let a := fun l : s.Labels => T'.h u l.val
  let g := transfer B q s
  let y (n) := globalLift P v H ∘ g n
  let b (n) := B.slope ∘ g n
  have ht (e) : Function.Injective (m ∘ s.role e) := hr.frame.transverse e.val
  have ha : OrchardTriple.FiniteRank.Incident s.role X m a := fun e => T'.incident u e.val
  have hg : GeneratedOne s.role X m a := s.generated hr.affine
  have hlim (l : s.Labels) : Tendsto (fun n => b n l) U (𝓝 (m l)) :=
    tr.slope_limit l.val.val
  have hy : ∀ᶠ n in U, Realization s.role (b n) (y n) := by
    filter_upwards [hZ,hz,tr.transfer_rows s] with n hn h₁ h₂
    exact ⟨h₁.inj (g := g n) hn,global_redraw (A := s.role) hv P H (g n) h₂⟩
  have hin : ∀ᶠ n in U, ∀ e, Function.Injective (b n ∘ s.role e) := by
    filter_upwards [tr.transfer_rows s] with n hn
    intro e
    obtain ⟨p,_,hp⟩ := hn e
    have hh : b n ∘ s.role e = B.slope ∘ B.atRole p :=
      funext fun i => congrArg B.slope (hp i)
    rw [hh]
    exact Cut.injective_role P p
  have hl := (Cut.complete_lift hr hs hw.block hw.data he).moving_tables
    (Cut.realization hr hs hw.block hw.data he) ha hg ht hlim hy hin hj
  filter_upwards [hl,hZ] with n hn hsub
  obtain ⟨C,hC⟩ := hn
  refine ⟨C,fun i hi => ?_⟩
  obtain ⟨l,rfl⟩ := hsub i hi
  exact hC l (mem_univ _)
end Rooted.Transport
end OrchardTriple.FiniteRank
end
end SourceRetarget
section SourceTight
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def markedTag (D : S.Data) (v : B.Decoration d) (f : Row d) (x : Index) :=
  observed S.plane B.root D.markedCells x ∧ f (v (B.atRole (B.lookup x) 0)) = 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def noFormat (P : B.Physical D) (v : B.Decoration d) (f : Row d) (H : Space d)
    (t j : ℕ) (x : Index) :=
  SpansOn (neighborhood D v f x t) (globalLift P v H) ∧
    ¬ HasTable (algebraicTable j) (globalLift P v H) (neighborhood D v f x t)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.tightly (h : MinimalBlock G v f H) (hS : Setting S k)
    (P : B.Physical D) (t J : ℕ) (he : 0 < ε) :
    ∃ j : ℕ, ∀ᶠ n in U, (((box 0 (J*n)).filter fun x =>
      markedTag D v f x ∧ noFormat P v f H t j x).card:ℝ) < ε*(n:ℝ)^2 := by
  by_contra! hfail
  let E (j n : ℕ) := (box 0 (J*n)).filter fun x =>
    markedTag D v f x ∧ noFormat P v f H t j x
  have ha (j) : ∀ᶠ n : ℕ in U, ε*(n:ℝ)^2 ≤ (E j n).card := hfail j
  obtain ⟨ν,hν,hb⟩ := slow _ ha
  have hp : Window.Populous J (fun n => E (ν n) n) :=
    ⟨.of_forall fun _ => filter_subset _ _,ε,he,hb.mono fun n hn => hn (ν n) le_rfl⟩
  obtain ⟨s,hp',hi,hs⟩ := hp.select (h.data.translate J)
  let q := Window.centers J s
  have hx : ∀ᶠ n in U, markedTag D v f (q n) ∧ noFormat P v f H t (ν n) (q n) :=
    hs.mono fun _ hn => (mem_filter.mp hn).2
  obtain ⟨B',w,tr,hu,hw,_⟩ := hp' hi (hx.mono fun _ hn => hn.1.1)
  have hc := tr.inherit hu h hw (hx.mono fun _ hn => hn.1.2)
  obtain ⟨P',T',b,hR⟩ := regular_of_list hS hw (hw.reproduces h.maximal)
  obtain ⟨m,hr,hl,hr',hh⟩ := hc.finite_core hS hR t
  let a := hc.block.slice T' (rootView b m)
  let Z := fun n => neighborhood D v f (q n) t
  have he' : ∀ᶠ n in U, ∀ i ∈ Z n, ∃ l, Transport.transfer B q a n l = i := by
    filter_upwards [tr.cover_neighborhood hu h.block t] with n hn
    intro l hx'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hn hx')
    let j : a.Labels := ⟨⟨z,hh z hz⟩,(mem_neighborhood.mp hz).2.2⟩
    exact ⟨j,rfl⟩
  have hz : ∀ᶠ n in U, SpansOn (Z n) (globalLift P v H) := hx.mono fun _ hn => hn.2.1
  have hres := tr.move_table P h.data.redraws hc hr hl hr' he' hz hν
  obtain ⟨_,hn,hx'⟩ := (hres.and hx).exists
  exact hx'.2.2 hn
end OrchardTriple.FiniteRank
end
end SourceTight
section SourceTagMarks
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem markedTag_at (D : S.Data) (v : B.Decoration d) (f : Row d) (p : B.Node) :
    markedTag D v f p.val ↔ B.chosen D p ∧ f (v (B.atRole p 0)) = 1 := by
  have hh : B.lookup p.val = p := dif_pos p.property
  exact and_congr (B.observed_at D.chosen p) (by rw [hh])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem markedTag_active {x : Index} (h : markedTag D v f x) :
    (B.lookup x).val = x ∧ B.chosen D (B.lookup x) := by
  obtain ⟨p,rfl,hp⟩ := B.observed_site h.1
  have hh : B.lookup p.val = p := dif_pos p.property
  rw [hh]
  exact ⟨rfl,hp⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.tag_gate (h : MinimalBlock G v f H) (x : Index) :
    gate (markedTag D v f x) = B.cells (readAt D v 0 f) x := by
  by_cases hx : S.active (S.atIndex B.root x)
  · let p : B.Node := ⟨x,hx⟩
    change gate (markedTag D v f p.val) = B.cells (readAt D v 0 f) p.val
    rw [markedTag_at,B.cells_node,readAt]
    by_cases hp : B.chosen D p
    · rcases h.block.1 _ (h.data.root.rich.good.chosen_live hp 0) with hz|hz <;> simp [gate,hp,hz]
    · simp [gate,hp]
  have hn : ¬markedTag D v f x := by
    intro ht
    exact hx ((markedTag_active ht).1 ▸ (B.lookup x).property)
  rw [gate_of_not hn,cells,dif_neg hx]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.tag_density (h : MinimalBlock G v f H) (P : B.Physical D) :
    ∃ c : ℝ, 0 < c ∧ Homogeneous (fun x => gate (markedTag D v f x)) c := by
  let g (x : Attribute d) := max 0 (f x)
  obtain ⟨p,hp,hf⟩ := h.block.2.2.1
  have hg : Continuous g := continuous_const.max (rowContinuous f)
  have hv := P.measured h.data.measured
  obtain ⟨c,hc,he⟩ := hv.marks (fun a => g (a 0).1) (by fun_prop)
  have ht : 0 < g (v (B.atRole p 0)) := by simp [g,hf]
  refine ⟨c,he (fun _ => le_max_left _ _) p hp ht,?_⟩
  have hu : readAt D v 0 f = readAt D v 0 g := by
    funext a
    unfold readAt g
    split
    · rename_i ha
      rcases h.block.1 _ (h.data.root.rich.good.chosen_live ha 0) with hz|hz <;> simp [hz]
    · rfl
  simp_rw [h.tag_gate,hu]
  exact hc
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.near_tag (h : MinimalBlock G v f H) (P : B.Physical D) (J : ℕ) :
    ∀ᶠ x in typical J, ∃ p ∈ box x.2.2 (2*x.1), markedTag D v f p := by
  obtain ⟨c,hc,hh⟩ := h.tag_density P
  filter_upwards [Homogeneous.wide hh hc 1 J] with x hx
  exact hx _ le_rfl _ (center_mem_box _ _)
end OrchardTriple.FiniteRank
end
end SourceTagMarks
section SourceNearTables
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.with_format (h : MinimalBlock G v f H) (hS : Setting S k)
    (P : B.Physical D) (J K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ᶠ x in typical J,
      ∀ p ∈ box x.2.2 (2*x.1), markedTag D v f p →
        ¬ noFormat P v f H ((K+2)*x.1) (b x.1) p := by
  let c (t : ℕ) := (((2*(2*t)+1)^2:ℕ):ℝ)
  have hc (t) : 0 < c t := by unfold c;positivity
  choose b hb using fun t => h.tightly hS P ((K+2)*t) (J+1) (div_pos (dyad_pos t) (hc t))
  refine ⟨b,eventually_typical.mpr fun ε he => ?_⟩
  filter_upwards [dyad_zero.eventually (gt_mem_nhds he)] with t ht
  filter_upwards [hb t,(eventually_ge_atTop (2*t)).filter_mono U_le] with n hn hn'
  let X := (box 0 ((J+1)*n)).filter fun p =>
    markedTag D v f p ∧ noFormat P v f H ((K+2)*t) (b t) p
  apply lt_of_le_of_lt (b := (X.card:ℝ) * c t)
  · unfold c
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    apply le_trans _ (show (X.biUnion (fun p => box p (2*t))).card ≤
      X.card * (2*(2*t)+1)^2 from card_biUnion_le.trans
      (by simp only [card_box,sum_const,smul_eq_mul,le_refl]))
    apply card_le_card
    intro q hq
    simp only [mem_filter] at hq
    obtain ⟨hq,hb'⟩ := hq
    push Not at hb'
    obtain ⟨p,hp,h₁,h₂⟩ := hb'
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨distant le_rfl hn' hq hp,h₁,h₂⟩,mem_box_comm.mp hp⟩
  apply (mul_lt_mul_of_pos_right hn (hc t)).trans_le
  rw [mul_right_comm,div_mul_cancel₀ _ (hc t).ne']
  exact mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.typical_tables (h : MinimalBlock G v f H) (hS : Setting S k)
    (P : B.Physical D) (J K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ᶠ x in typical J,
      ∀ Z ⊆ neighborhood D v f x.2.2 (K*x.1), SpansOn Z (globalLift P v H) →
        HasTable (algebraicTable (b x.1)) (globalLift P v H) Z := by
  obtain ⟨b,hb⟩ := h.with_format hS P J K
  refine ⟨b,?_⟩
  filter_upwards [hb,h.near_tag P J] with x hx hy
  obtain ⟨p,hp,hp'⟩ := hy
  intro Z hZ hs
  have hh : Z ⊆ neighborhood D v f p ((K+2)*x.1) := by
    apply hZ.trans
    apply near_subset
    rw [add_mul]
    exact fun _ hl => mem_box_add hl (mem_box_comm.mp hp)
  have he : HasTable (algebraicTable (b x.1)) (globalLift P v H)
      (neighborhood D v f p ((K+2)*x.1)) :=
    Classical.byContradiction fun ht => hx p hp hp' ⟨hs.mono hh,ht⟩
  exact he.mono (Subset.refl _) hh
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.moving_format (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G (typical J) (moving η)) (K : ℕ) :
    ∃ b : ℕ → ℕ, (∀ᶠ x in typical J, let Z := tagged v f ((moving η x).active G B K)
      SpansOn Z (globalLift P v H) → HasTable (algebraicTable (b x.1)) (globalLift P v H) Z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J, HyperSmall (tagged v f ((moving η x).active G B K))
        (globalLift P v H) (ε*x.1) := by
  obtain ⟨b,hb⟩ := h.typical_tables hS P J K
  obtain ⟨Z⟩ := P.good.routing
  exact ⟨b,hb.mono fun _ hx => hx _ (active_subset _ _ _),fun _ he => h.global_small hS s Z K he⟩
end OrchardTriple.FiniteRank
end
end SourceNearTables
section SourceAllowed
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
variable {α : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Allowed (M : ℝ) (U : Finset ℝ) (x : α → E) (c : α → Bool) :=
  ∀ (I : Finset α) (t : ℝ), 0 < t → (∀ i ∈ I, x i ≠ 0) →
    HasTable U x I → HyperSmall I x t →
    ∃ b : Bool, ((I.filter fun l => c l ≠ b).card:ℝ) ≤ M*t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Allowed.mono {M : ℝ} {U V : Finset ℝ} {x : α → E} {c : α → Bool}
    (h : Allowed M V x c) (hu : U ⊆ V) : Allowed M U x c :=
  fun I t ht hn hh => h I t ht hn (hh.mono hu (Subset.refl _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Allowed.minority {M : ℝ} {U : Finset ℝ} {x : α → E} {c : α → Bool}
    (h : Allowed M U x c) (hM : 1 ≤ M)
    {I : Finset α} (hn : ∀ i ∈ I, x i ≠ 0) (hh : SpansOn I x → HasTable U x I)
    (ht : 0 < t) (hs : HyperSmall I x t) :
    ∃ b : Bool, ((I.filter fun l => c l ≠ b).card:ℝ) ≤ M*t := by
  by_cases hi : t ≤ I.card
  · exact h I t ht hn (hh (hs.spans hi)) hs
  exact ⟨false,(Nat.cast_le.mpr (card_filter_le _ _)).trans
    ((le_of_not_ge hi).trans (le_mul_of_one_le_left ht.le hM))⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem Block.nonzero (h : Block D v f H) (P : B.Physical D) {l : B.Carrier}
    (hl : B.live D l) (hf : f (v l) = 1) : globalLift P v H l ≠ 0 := by
  intro he
  have hz : (restrictAttr H (v l)).val = 0 := congrArg (fun x : LiftSpace H => x.1.val) he
  rw [attr_coe (h.2.2.2 l hl hf)] at hz
  rw [hz,map_zero] at hf
  exact zero_ne_one hf
variable {M : ℝ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def colors (M : ℝ) (P : B.Physical D) (v : B.Decoration d) (H : Space d) (j : ℕ) :=
  {c | Allowed M (algebraicTable j) (globalLift P v H) c}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem MinimalBlock.minorities (h : MinimalBlock G v f H) (hS : Setting S k)
    (s : Survey P G (typical J) (moving η)) (hM : 1 ≤ M) (K : ℕ) :
    ∃ b : ℕ → ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in typical J,
      ∀ c ∈ colors M P v H (b x.1), ∃ z : Bool,
        (((tagged v f ((moving η x).active G B K)).filter fun l => c l ≠ z).card:ℝ) ≤ ε*x.1 := by
  obtain ⟨b,hb,hh⟩ := h.moving_format hS s K
  refine ⟨b,fun ε he => ?_⟩
  have hm : 0 < M := one_pos.trans_le hM
  filter_upwards [hb,hh _ (div_pos he hm),s.pos] with x hx hx' h₀
  intro c hc
  have hn : ∀ l ∈ tagged v f ((moving η x).active G B K), globalLift P v H l ≠ 0 := by
    intro l hl
    obtain ⟨hl',hz⟩ := mem_filter.mp hl
    exact h.block.nonzero P (mem_active.mp hl').1 hz
  have hp : (0:ℝ) < x.1 := by exact_mod_cast (show 0 < x.1 from h₀)
  obtain ⟨z,hz⟩ := Allowed.minority hc hM hn hx (mul_pos (div_pos he hm) hp) hx'
  rw [← mul_assoc,mul_div_cancel₀ _ hm.ne'] at hz
  exact ⟨z,hz⟩
end OrchardTriple.FiniteRank
end
end SourceAllowed
section SourceMaxCosts
open Finset Filter Topology EuclideanGeometry
open scoped Classical
noncomputable section
namespace OrchardTriple.FiniteRank
open Arrays Rooted Sweep
variable {L a δ : ℝ} {S : Patches L a δ} {B B' : Rooted S}
    {D : S.Data} {G : Schedule D.tests} {P : B.Physical D} {d : ℕ}
    {v : B.Decoration d} {w : B'.Decoration d} {T : Cut P G} {ν : ℕ → ℕ}
    {k J : ℕ}
open MeasureTheory
variable {ι : Type*} {F : Filter ι} {Y : ι → View} {K : ℕ} {u : View} {ε t b : ℝ}
variable {f : Row d} {H : Space d} {η : ℕ → ℕ} {N : ℕ}
namespace Sweep
variable {α : Type*} {loc : α → Index} {W : ℕ → Finset α} {V : Τ → Finset α}
    {a₁ : α → ℝ} {c : ℝ} {ok : Τ → Prop}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def captured (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α) (V : Τ → Finset α)
    (ok : Τ → Prop) (b : α → ℝ) (x : Τ) :=
  if ok x ∧ V x ⊆ W x.2.1 then
    localSum P loc V (fun n i => front P n (loc i)*b i) x else 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def overhead (P : B.Physical D) (loc : α → Index) (W : ℕ → Finset α) (V : Τ → Finset α)
    (ok : Τ → Prop) (b : α → ℝ) (x : Τ) :=
  covered P loc W (fun _ => b) x - captured P loc W V ok b x
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem captured_nn {x : Τ} (h : ∀ i ∈ W x.2.1, 0 ≤ a₁ i) :
    0 ≤ captured P loc W V ok a₁ x := by
  unfold captured
  split
  · rename_i hu
    exact div_nonneg (sum_nonneg fun i hi => mul_nonneg (kernel_nonneg _)
      (mul_nonneg (cutoff_nonneg _) (h i (hu.2 hi)))) (sq_nonneg _)
  · exact le_rfl

end Sweep
end OrchardTriple.FiniteRank
end
end SourceMaxCosts
end
end
