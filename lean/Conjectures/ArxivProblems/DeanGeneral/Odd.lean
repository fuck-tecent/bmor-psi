import Conjectures.ArxivProblems.DeanGeneral.OddCycles

/- Open Math Agents #103669, jeongminl and contributors, Apache 2.0.
   Ported to the finite graph statement. -/

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem port_boundary_interval {m i j : ℕ} {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (hi : i<2*m) (hj : j<2*m) (ij : i ≠ j) {u v : V} (uv : u ≠ v)
    (uo : u ∉ vertexSet f (2*m)) (vo : v ∉ vertexSet f (2*m)) (ui : G.Adj u (f i)) (vj : G.Adj v (f j))
    {n : ℕ} (lo : circularGap m i j+2 ≤ n) (up : n ≤ 2*m-circularGap m i j+2)
    (par : n % 2=circularGap m i j % 2) : n ∈ Through G u v (vertexSet f (2*m)) := by
  have core : PathIn G (vertexSet f (2*m)) (f i) (f j) (n-2) := by
    rcases lt_or_gt_of_ne ij with lt|gt
    · apply p.pair_paths (Or.inr rfl) lt hj
      unfold PairRange
      dsimp [circularGap] at *
      omega
    · apply PathIn.rev
      apply p.pair_paths (Or.inr rfl) gt hi
      unfold PairRange
      dsimp [circularGap] at *
      omega
  obtain ⟨q,hq,lq,S⟩ := with_attachments core ui vj uo vo uv
  exact ⟨q,hq,lq.trans (by omega),S⟩

theorem close_regular_port {W : Type} {B : SimpleGraph W} (e : B ↪g G)
    {m : ℕ} (hm : 5 ≤ m) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool)
    (fresh : ∀ w, e w ∉ vertexSet f (2*m)) {u v : W} (q : B.Walk u v) (hq : q.IsPath) (pos : 0<q.length)
    (du : m ≤ 2*(G.neighborFinset (e u) ∩ (range (2*m)).image f).card)
    (dv : m ≤ 2*(G.neighborFinset (e v) ∩ (range (2*m)).image f).card)
    (regular : (G.neighborFinset (e u) ∩ (range (2*m)).image f) ≠ (G.neighborFinset (e v) ∩ (range (2*m)).image f) ∨
      m < (G.neighborFinset (e u) ∩ (range (2*m)).image f).card+(G.neighborFinset (e v) ∩ (range (2*m)).image f).card)
    {n : ℕ} (low : 4-q.length % 2 ≤ n) (upper : n ≤ 2*m+q.length % 2) (par : n % 2=q.length % 2) :
    q.length+n ∈ G.cycleLengths := by
  have ne : e u ≠ e v := fun eq => by have := (hq.nil_iff_eq.mpr (e.injective eq)).length_eq_zero; omega
  obtain ⟨i,hi,j,hj,ij,ui,vj,gap⟩ := dense_regular_ports hm p.boundary color du dv regular
  let g := circularGap m i j
  change g=1 ∨ g=2 at gap
  have get := fun {z} (lo : g+2 ≤ z) (up : z ≤ 2*m-g+2) (par : z % 2=g % 2) =>
    port_boundary_interval p hi hj ij ne (fresh u) (fresh v) ui vj lo up par
  obtain ⟨w,_,lw,_⟩ := get (z := g+2) le_rfl (by omega) (by omega)
  let ext := q.map e.toHom
  have eq := (color.even_length_iff_congr w).trans (color.even_length_iff_congr ext).symm
  rw [Nat.even_iff,Nat.even_iff,lw,Walk.length_map] at eq
  have inner := get (z := n) (by omega) (by omega) (by omega)
  have outer : q.length ∈ Through G (e u) (e v) (Set.range e) := by
    refine ⟨ext,hq.map e.injective,by simp [ext],?_⟩
    intro a ha
    change a ∈ (q.map e.toHom).support at ha
    rw [Walk.support_map,List.mem_map] at ha
    obtain ⟨b,_,rfl⟩ := ha
    exact Or.inr (Or.inr ⟨b,rfl⟩)
  have dis : Disjoint (Set.range e) (vertexSet f (2*m)) := Set.disjoint_left.mpr (by rintro _ ⟨b,rfl⟩; exact fresh b)
  exact (sum_through ne dis outer inner).resolve_left (by change q.length+n ≠ 2; omega)

theorem regular_port_run_cycles {W : Type} {B : SimpleGraph W} (e : B ↪g G)
    {m k : ℕ} (hm : 5 ≤ m) (near : k=m+1 ∨ k=m+2) (odd : Odd k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (color : G.Coloring Bool) (fresh : ∀ w, e w ∉ vertexSet f (2*m))
    {L R : Finset W} {a d : ℕ} (ds : d=1 ∨ d=2) (enough : k=m+1 ∨ d=2)
    (F : ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i) :
    let N := fun w => G.neighborFinset (e w) ∩ (range (2*m)).image f
    (∀ u ∈ L, m ≤ 2*(N u).card) → (∀ v ∈ R, m ≤ 2*(N v).card) →
    (∀ u ∈ L, ∀ v ∈ R, u ≠ v → N u ≠ N v ∨ m < (N u).card+(N v).card) →
    ∃ l ∈ G.cycleLengths, k ∣ l := by
  let N := fun w => G.neighborFinset (e w) ∩ (range (2*m)).image f
  change (∀ u ∈ L, m ≤ 2*(N u).card) → (∀ v ∈ R, m ≤ 2*(N v).card) →
    (∀ u ∈ L, ∀ v ∈ R, u ≠ v → N u ≠ N v ∨ m < (N u).card+(N v).card) → _
  intro dl dr regular
  have close (i : ℕ) (hi : i<4) (pos : 0<a+d*i) (l : ℕ)
      (lo : 4-(a+d*i) % 2 ≤ l) (up : l ≤ 2*m+(a+d*i) % 2) (par : l % 2=(a+d*i) % 2) :
      a+d*i+l ∈ G.cycleLengths := by
    obtain ⟨u,ul,v,vr,q,hq,len⟩ := F i hi
    have ne : u ≠ v := fun eq => by have := (hq.nil_iff_eq.mpr eq).length_eq_zero; omega
    exact len ▸ close_regular_port e hm p color fresh q hq (by omega) (dl u ul) (dr v vr)
      (regular u ul v vr ne) (len ▸ lo) (len ▸ up) (len ▸ par)
  by_cases zero : a=0
  · have cyc := close 2 (by decide) (by rcases ds with rfl|rfl <;> omega) (2*k-2*d)
      (by rcases ds with rfl|rfl <;> omega) (by rcases ds with rfl|rfl <;> omega)
      (by rcases ds with rfl|rfl <;> omega)
    exact ⟨2*k,(show a+d*2+(2*k-2*d)=2*k by omega) ▸ cyc,by simp⟩
  let start := a+(4-a % 2)
  apply divisible_of_odd_step_two (a := start) odd
  intro j hj
  by_cases early : start+2*j ≤ a+2*m+a % 2
  · have h := close 0 (by decide) (by omega) (start+2*j-a)
      (by dsimp [start]; omega) (by omega) (by dsimp [start]; omega)
    exact (show a+d*0+(start+2*j-a)=start+2*j by dsimp [start]; omega) ▸ h
  · have h := close 3 (by decide) (by rcases ds with rfl|rfl <;> omega) (start+2*j-(a+3*d))
      (by dsimp [start] at *; rcases ds with rfl|rfl <;> omega)
      (by dsimp [start] at *; rcases ds with rfl|rfl <;> omega)
      (by dsimp [start] at *; rcases ds with rfl|rfl <;> omega)
    exact (show a+d*3+(start+2*j-(a+3*d))=start+2*j by dsimp [start] at *; rcases ds with rfl|rfl <;> omega) ▸ h

theorem equal_six_port_run_cycles {W : Type} {B : SimpleGraph W} (e : B ↪g G)
    {f : ℕ → V} (p : EarPolygon G 2 12 f) (color : G.Coloring Bool) (fresh : ∀ w, e w ∉ vertexSet f 12)
    {L R : Finset W} {a : ℕ}
    (F : ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+2*i) :
    let N := fun w => G.neighborFinset (e w) ∩ (range 12).image f
    (∀ u ∈ L, 3 ≤ (N u).card) → (∀ u ∈ L, ∀ v ∈ R, N u=N v) →
    ∃ l ∈ G.cycleLengths, 7 ∣ l := by
  let N := fun w => G.neighborFinset (e w) ∩ (range 12).image f
  change (∀ u ∈ L, 3 ≤ (N u).card) → (∀ u ∈ L, ∀ v ∈ R, N u=N v) → _
  intro density same
  have close (i : ℕ) (hi : i<4) (pos : 0<a+2*i) (l : ℕ) (pick : l=2 ∨ l=6 ∨ l=8 ∨ l=10) :
      a+2*i+l ∈ G.cycleLengths := by
    obtain ⟨u,ul,v,vr,q,hq,len⟩ := F i hi
    have ne : e u ≠ e v := fun z => by have := (hq.nil_iff_eq.mpr (e.injective z)).length_eq_zero; omega
    have du := density u ul
    have eq := same u ul v vr
    have dv : 3 ≤ (N v).card := eq ▸ du
    obtain ⟨c,cu⟩ := card_pos.mp (by omega : 0 < (N u).card)
    have cv : c ∈ N v := eq ▸ cu
    have uc := (G.mem_neighborFinset _ _).mp (mem_inter.mp cu).1
    have vc := (G.mem_neighborFinset _ _).mp (mem_inter.mp cv).1
    obtain ⟨b,hb,bc⟩ := mem_image.mp (mem_inter.mp cu).2
    have short : 2 ∈ Through G (e u) (e v) (vertexSet f 12) := by
      refine ⟨.cons uc vc.symm.toWalk,?_,rfl,?_⟩
      · simp [Adj.toWalk,Walk.cons_isPath_iff,uc.ne,vc.ne.symm,ne]
      · intro z hz
        simp [Adj.toWalk] at hz
        rcases hz with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨b,mem_range.mp hb,bc.trans h.symm⟩)
        · exact Or.inr (Or.inl h)
    have inner : l ∈ Through G (e u) (e v) (vertexSet f 12) := by
      rcases pick with rfl|reg
      · exact short
      obtain ⟨i,hi,j,hj,ij,ui,vj,A⟩ := tetragonal_attachment_distances (m := 6) (t := 3) (by decide)
        (by decide) p.boundary color du dv
      let h := circularGap 6 i j
      have bound : h ≤ 4 := A.elim (fun h => h.trans (by decide)) And.right
      have start := port_boundary_interval (m := 6) p hi hj ij ne (fresh u) (fresh v) ui vj
        (n := h+2) le_rfl (by change h+2 ≤ 12-h+2; omega) (by change (h+2) % 2=h % 2; omega)
      obtain ⟨w,_,lw,_⟩ := start
      obtain ⟨q',_,lq,_⟩ := short
      have samepar := (color.even_length_iff_congr w).trans (color.even_length_iff_congr q').symm
      rw [Nat.even_iff,Nat.even_iff,lw,lq] at samepar
      exact port_boundary_interval (m := 6) p hi hj ij ne (fresh u) (fresh v) ui vj
        (by change h+2 ≤ l; omega) (by change l ≤ 12-h+2; omega) (by change l % 2=h % 2; omega)
    have ext : a+2*i ∈ Through G (e u) (e v) (Set.range e) := by
      refine ⟨q.map e.toHom,hq.map e.injective,by simpa using len,?_⟩
      intro x hx
      rw [Walk.support_map,List.mem_map] at hx
      obtain ⟨b,_,rfl⟩ := hx
      exact Or.inr (Or.inr ⟨b,rfl⟩)
    have dis : Disjoint (Set.range e) (vertexSet f 12) := Set.disjoint_left.mpr (by rintro _ ⟨w,rfl⟩; exact fresh w)
    exact (sum_through ne dis ext inner).resolve_left (by change a+2*i+l ≠ 2; omega)
  by_cases zero : a=0
  · exact ⟨14,(show a+2*2+10=14 by omega) ▸ close 2 (by decide) (by omega) 10 (by simp),by decide⟩
  apply divisible_of_odd_step_two (k := 7) (a := a+2) (by decide)
  intro j hj
  by_cases low : j<4
  · exact (show a+2*j+2=a+2+2*j by omega) ▸ close j low (by omega) 2 (Or.inl rfl)
  by_cases mid : j<6
  · exact (show a+2*(j-2)+6=a+2+2*j by omega) ▸ close (j-2) (by omega) (by omega) 6 (by simp)
  exact (show a+2*3+8=a+2+2*j by omega) ▸ close 3 (by decide) (by omega) 8 (by simp)

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanBlocks DeanProgressions DeanSeparations Finset

theorem port_partition {W A : Type} [DecidableEq W] (D : Finset W) (big : 2 ≤ D.card) (mark : W → A) :
    ∃ L R : Finset W, L.Nonempty ∧ R.Nonempty ∧ L ∪ R=D ∧
      ((∀ x ∈ L, ∀ y ∈ R, mark x ≠ mark y) ∨ (∀ x ∈ L, ∀ y ∈ R, mark x=mark y)) := by
  classical
  obtain ⟨a,ad⟩ := card_pos.mp (by omega : 0<D.card)
  by_cases all : ∀ y ∈ D, mark a=mark y
  · obtain ⟨y,yd,ya⟩ := exists_mem_ne big a
    refine ⟨{a},D.erase a,⟨a,mem_singleton_self _⟩,⟨y,mem_erase.mpr ⟨ya,yd⟩⟩,by simp [ad],Or.inr ?_⟩
    intro x hx y hy
    exact (mem_singleton.mp hx) ▸ all y (mem_erase.mp hy).2
  · push Not at all
    obtain ⟨b,bd,ne⟩ := all
    let L := D.filter (fun x => mark a=mark x)
    let R := D.filter (fun x => mark a ≠ mark x)
    refine ⟨L,R,⟨a,mem_filter.mpr ⟨ad,rfl⟩⟩,⟨b,mem_filter.mpr ⟨bd,ne⟩⟩,?_,Or.inl ?_⟩
    · ext x
      simp [L,R]
      tauto
    · intro x hx y hy e
      exact (mem_filter.mp hy).2 ((mem_filter.mp hx).2.trans e)

theorem port_step_two {V W : Type} {G : SimpleGraph V} {B : SimpleGraph W} (e : B ↪g G)
    (color : G.Coloring Bool) {L R : Finset W} {a d : ℕ} (step : d=1 ∨ d=2)
    (F : ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i)
    (fixed : (∀ x ∈ L, ∀ y ∈ R, color (e x) ≠ color (e y)) ∨
      (∀ x ∈ L, ∀ y ∈ R, color (e x)=color (e y))) : d=2 := by
  obtain ⟨u,ul,v,vr,p,_,p0⟩ := F 0 (by decide)
  obtain ⟨x,xl,y,yr,q,_,q1⟩ := F 1 (by decide)
  have h := color.even_length_iff_congr (p.map e.toHom)
  have h' := color.even_length_iff_congr (q.map e.toHom)
  rw [Walk.length_map,← Bool.eq_iff_iff,Nat.even_iff,p0] at h
  rw [Walk.length_map,← Bool.eq_iff_iff,Nat.even_iff,q1] at h'
  simp only [Nat.mul_zero,Nat.add_zero] at h
  simp only [Nat.mul_one] at h'
  rcases fixed with off|on
  · have h₀ := h.not.mpr (off u ul v vr)
    have h₁ := h'.not.mpr (off x xl y yr)
    omega
  · have h₀ := h.mpr (on u ul v vr)
    have h₁ := h'.mpr (on x xl y yr)
    omega

theorem dense_end_block_cycles {V W : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype W] [DecidableEq W] (B : SimpleGraph W) [DecidableRel B.Adj] (e : B ↪g G)
    {k m : ℕ} (hk : 7 ≤ k) (hm : 5 ≤ m) (mk : m<k) (odd : Odd k) {f : ℕ → V}
    (p : EarPolygon G 2 (2*m) f) (color : G.Coloring Bool) (fresh : ∀ w, e w ∉ vertexSet f (2*m))
    (two : IsTwoConn B) (b : W) (loss : W → ℕ)
    (deg : ∀ w ≠ b, k ≤ B.degree w + loss w) (cap : ∀ w ≠ b, loss w ≤ m-2)
    (direct : ∀ w ≠ b, 2 ≤ loss w → loss w = (G.neighborFinset (e w) ∩ (range (2*m)).image f).card)
    {u v : W} (ub : u ≠ b) (vb : v ≠ b) (uv : u ≠ v) (du : k-4 ≤ loss u) (dv : k-4 ≤ loss v)
    (rooted : RootedPathTheorem 5) : ∃ l ∈ G.cycleLengths, k ∣ l := by
  classical
  let C := (range (2*m)).image f
  let N := fun w => G.neighborFinset (e w) ∩ C
  let D := univ.filter (fun w => w ≠ b ∧ k-4 ≤ loss w)
  let T := D.filter (fun w => k-3 ≤ loss w)
  have memD (w : W) : w ∈ D ↔ w ≠ b ∧ k-4 ≤ loss w := by simp [D]
  have ud := (memD u).mpr ⟨ub,du⟩
  have vd := (memD v).mpr ⟨vb,dv⟩
  have big : 2 ≤ D.card := by
    have h := card_le_card (insert_subset ud (singleton_subset_iff.mpr vd))
    rwa [card_pair uv] at h
  have size := big.trans (card_le_univ D)
  have near : k=m+1 ∨ k=m+2 := by have := cap u ub; omega
  have dl (w : W) (wd : w ∈ D) : k-4 ≤ (N w).card := by
    obtain ⟨wb,h⟩ := (memD _).mp wd
    exact direct w wb (by omega) ▸ h
  have half (w : W) (wd : w ∈ D) : m ≤ 2*(N w).card := by have := dl w wd; omega
  have make (L R : Finset W) (lne : L.Nonempty) (rne : R.Nonempty) (union : L ∪ R=D)
      (twice : ∀ w ∈ T, w ∈ L ∧ w ∈ R) :
      ∃ a d, (d=1 ∨ d=2) ∧ ∀ i<4, ∃ u ∈ L, ∃ v ∈ R, ∃ q : B.Walk u v, q.IsPath ∧ q.length=a+d*i := by
    let P := fun c : Bool => if c then R else L
    have survive (w : W) : ∃ c, ∃ z ∈ P c, z ≠ w := by
      obtain ⟨z,zd,zw⟩ := exists_mem_ne big w
      rcases mem_union.mp (union ▸ zd) with h|h
      · exact ⟨false,z,h,zw⟩
      · exact ⟨true,z,h,zw⟩
    apply dense_port_paths B two size P (fun c => by cases c <;> assumption) survive b _ rooted
    intro w wb
    have d := deg w wb
    have c := cap w wb
    change 5 ≤ B.degree w + (if w ∈ L then 1 else 0) + (if w ∈ R then 1 else 0)
    by_cases three : k-3 ≤ loss w
    · have wd := (memD _).mpr ⟨wb,by omega⟩
      obtain ⟨l,r⟩ := twice w (mem_filter.mpr ⟨wd,three⟩)
      rw [ite_eq_left l,ite_eq_left r]
      omega
    by_cases four : k-4 ≤ loss w
    · have wd := (memD _).mpr ⟨wb,four⟩
      have pick : w ∈ L ∨ w ∈ R := mem_union.mp (union ▸ wd)
      rcases pick with l|r
      · rw [ite_eq_left l]
        split_ifs <;> omega
      · rw [ite_eq_left r]
        split_ifs <;> omega
    · split_ifs <;> omega
  by_cases has : T.Nonempty
  · obtain ⟨z,zt⟩ := has
    have zbig := (mem_filter.mp zt).2
    have zcap := cap z ((memD _).mp (mem_filter.mp zt).1).1
    have terminal : k=m+1 := by omega
    have tsub : T ⊆ D := filter_subset ..
    obtain ⟨a,d,ds,F⟩ := make D T ⟨u,ud⟩ ⟨z,zt⟩ (union_eq_left.mpr tsub) (fun _ ht => ⟨tsub ht,ht⟩)
    apply regular_port_run_cycles e hm near odd p color fresh ds (Or.inl terminal) F half (fun y yt => half y (tsub yt))
    intro x xd y yt _
    right
    have xdeg := dl x xd
    obtain ⟨yd,ly⟩ := mem_filter.mp yt
    have eq := direct y ((memD _).mp yd).1 (by omega)
    change loss y=(N y).card at eq
    change m < (N x).card+(N y).card
    omega
  have empty (L R : Finset W) (w : W) (wt : w ∈ T) : w ∈ L ∧ w ∈ R := (has ⟨w,wt⟩).elim
  by_cases terminal : k=m+1
  · obtain ⟨L,R,ln,rn,union,marks⟩ := port_partition D big N
    have lsub : L ⊆ D := union ▸ subset_union_left
    have rsub : R ⊆ D := union ▸ subset_union_right
    obtain ⟨a,d,ds,F⟩ := make L R ln rn union (empty L R)
    by_cases strict : 6 < m
    · apply regular_port_run_cycles e hm near odd p color fresh ds (Or.inl terminal) F
        (fun x h => half x (lsub h)) (fun y h => half y (rsub h))
      intro x xl y yr _
      right
      have := dl x (lsub xl)
      have := dl y (rsub yr)
      change m < (N x).card+(N y).card
      omega
    rcases marks with diff|same
    · exact regular_port_run_cycles e hm near odd p color fresh ds (Or.inl terminal) F
        (fun x h => half x (lsub h)) (fun y h => half y (rsub h)) (fun x xl y yr _ => Or.inl (diff x xl y yr))
    · obtain rfl : m=6 := by omega
      obtain rfl : k=7 := by omega
      have fixed (x : W) (xl : x ∈ L) (y : W) (yr : y ∈ R) : color (e x)=color (e y) := by
        have h := dl x (lsub xl)
        obtain ⟨t,tx⟩ := card_pos.mp (by omega : 0 < (N x).card)
        have ty : t ∈ N y := same x xl y yr ▸ tx
        have a := color.valid ((G.mem_neighborFinset _ _).mp (mem_inter.mp tx).1)
        have b := color.valid ((G.mem_neighborFinset _ _).mp (mem_inter.mp ty).1)
        revert a b
        generalize color (e x)=i
        generalize color (e y)=j
        generalize color t=c
        decide +revert
      obtain rfl := port_step_two e color ds F (Or.inr fixed)
      exact equal_six_port_run_cycles e p color fresh F (fun x h => dl x (lsub h)) same
  · obtain ⟨L,R,ln,rn,union,labels⟩ := port_partition D big (fun w => color (e w))
    have lsub : L ⊆ D := union ▸ subset_union_left
    have rsub : R ⊆ D := union ▸ subset_union_right
    obtain ⟨a,d,ds,F⟩ := make L R ln rn union (empty L R)
    have step := port_step_two e color ds F labels
    apply regular_port_run_cycles e hm near odd p color fresh ds (Or.inr step) F
      (fun x h => half x (lsub h)) (fun y h => half y (rsub h))
    intro x xl y yr _
    right
    have := dl x (lsub xl)
    have := dl y (rsub yr)
    change m < (N x).card+(N y).card
    omega

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanShortest DeanProgressions DeanWeak DeanSeparations DeanBlocks Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem bipartite_tetragonal_high_component {m k : ℕ} (hm : 5 ≤ m) (mk : m<k) (hk : 7 ≤ k)
    (odd : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (M : Finset V) (big : 2 ≤ M.card) (conn : (G.induce (M : Set V)).Connected) (r : V)
    (high : ∀ v ≠ r, k ≤ G.degree v) (paths : ∀ j, 5 ≤ j → RootedPathTheorem j) :
    let C := (range (2*m)).image f
    let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    let X := C ∪ R
    let d := fun v => (G.neighborFinset v ∩ X).card
    Disjoint M X → (∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X) →
    (∀ v ∈ M, d v ≤ m-2) →
    (∀ v ∈ M, (∃ a ∈ R, G.Adj v a) → d v ≤ 1) →
    (∃ z ∈ M, 3 ≤ d z) →
    (∃ l ∈ G.cycleLengths, k ∣ l) := by
  classical
  let C := (range (2*m)).image f
  let R := (univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  let d := fun v => (G.neighborFinset v ∩ X).card
  change Disjoint M X → (∀ v ∈ M, ∀ w ∉ M, G.Adj v w → w ∈ X) →
    (∀ v ∈ M, d v ≤ m-2) → (∀ v ∈ M, (∃ a ∈ R, G.Adj v a) → d v ≤ 1) →
    (∃ z ∈ M, 3 ≤ d z) → _
  intro sep boundary cap one large
  have dis := Finset.disjoint_coe.mpr sep
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have cX (j : ℕ) (hj : j<2*m) : f j ∈ X := mem_union_left _ ((memC _).mpr ⟨j,hj,rfl⟩)
  have sp : Disjoint (M : Set V) (vertexSet f (2*m)) := Set.disjoint_left.mpr
    (fun a am ac => Finset.disjoint_left.mp sep am (mem_union_left _ ((memC _).mpr ac)))
  have two := two_connected G weak
  obtain ⟨w,wm,wr⟩ := exists_mem_ne big r
  let sees := fun v : V => ∃ a ∈ R, G.Adj v a
  have only (v : V) (h : ¬ sees v) : (G.neighborFinset v ∩ C).card = d v := by
    apply congrArg Finset.card
    ext a
    simp only [X,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1,Or.inl h.2⟩,fun t => ⟨t.1,t.2.resolve_right
      (fun ar => h ⟨a,ar,(G.mem_neighborFinset _ _).mp t.1⟩)⟩⟩
  have outcome := component_pivot_or_dense_end_block G X (f 0) (cX 0 (by omega)) two
    (k := k) (L := m-2) (by omega) r high M conn dis boundary ⟨w,wm,wr⟩ (fun t tm _ => cap t tm)
    5 (by omega) (∃ z ∈ G.cycleLengths, k ∣ z) (by
      intro W _ _ B _ e b bt inside degree lim u v ub vb uv hu hv
      apply dense_end_block_cycles B e hk hm mk odd p color (fun w => Set.disjoint_left.mp sp (inside w))
        bt b (fun w => d (e w)) degree lim _ ub vb uv (by change k-5 < d (e u) at hu; omega)
          (by change k-5 < d (e v) at hv; omega) (paths 5 le_rfl)
      intro w _ density
      apply (only (e w) _).symm
      intro h
      have bound := one (e w) (inside w) h
      change 2 ≤ d (e w) at density
      omega)
  rcases outcome with doneCase|⟨u,um,_,du,F⟩
  · exact doneCase
  change 1 ≤ d u at du
  obtain ⟨w,wm,wu⟩ := exists_mem_ne big u
  obtain ⟨v,vs,maxv⟩ := exists_max_image (M.erase u) d ⟨w,mem_erase.mpr ⟨wu,wm⟩⟩
  obtain ⟨vu,vm⟩ := mem_erase.mp vs
  obtain ⟨a,ha⟩ := card_pos.mp du
  obtain ⟨ua,ax⟩ := mem_inter.mp ha
  have ao : a ∉ M := fun h => Finset.disjoint_left.mp sep h ax
  have twoOut : ∃ b ∉ M, b ≠ a := by
    by_cases e : f 0=a
    · exact ⟨f 1,fun h => Finset.disjoint_left.mp sep h (cX 1 (by omega)),fun h =>
        (p.boundary.step 0 (by omega)).ne (e.trans h.symm)⟩
    · exact ⟨f 0,fun h => Finset.disjoint_left.mp sep h (cX 0 (by omega)),e⟩
  obtain ⟨t,tm,_,_,b,bm,tu,_,_,tb⟩ := disjoint_attachment_edges two M um ao
    ((G.mem_neighborFinset _ _).mp ua) ⟨w,wm,wu⟩ twoOut
  have dv : 1 ≤ d v := (card_pos.mpr ⟨b,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr tb,boundary _ tm _ bm tb⟩⟩ :
    0 < d t).trans_le (maxv t (mem_erase.mpr ⟨tu,tm⟩))
  let s := min (d v) (d u)
  have pos : 1 ≤ s := le_min dv du
  have su : s ≤ d u := Nat.min_le_right ..
  have sv : s ≤ d v := Nat.min_le_left ..
  have room : s+2 ≤ m := by have := cap u um; omega
  have top : 3 ≤ d u ∨ 3 ≤ d v := by
    obtain ⟨z,zm,dz⟩ := large
    by_cases eq : z=u
    · exact Or.inl (eq ▸ dz)
    · exact Or.inr (dz.trans (maxv z (mem_erase.mpr ⟨eq,zm⟩)))
  have ext : Admissible (Through G u v (M : Set V)) (k-s-1) :=
    F v vm vu.symm (d v) (fun w wm wu _ _ => maxv w (mem_erase.mpr ⟨wu,wm⟩)) (paths _ (Nat.le_max_left ..))
  have simple {w : V} (dm : 1 ≤ d w) (off : ¬ sees w) : ∃ x ∈ C, G.Adj w x := by
    obtain ⟨x,hx⟩ := card_pos.mp ((only w off) ▸ dm)
    exact ⟨x,(mem_inter.mp hx).2,(G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩
  have short (b : s ≤ 2) : Admissible (Through G u v (M : Set V)) (k-3) := by
    obtain ⟨a,d,step,E⟩ := ext
    exact ⟨a,d,step,fun i hi => E i (by omega)⟩
  have rc {b : V} (br : b ∈ R) : b ∉ C := (mem_sdiff.mp (mem_filter.mp br).1).2
  by_cases ur : sees u
  · obtain ⟨b,br,ub⟩ := ur
    have d1 := one u um ⟨b,br,ub⟩
    have off : ¬ sees v := fun h => by have := one v vm h; omega
    obtain ⟨a,ac,va⟩ := simple dv off
    exact bipartite_tetragonal_heavy_ends hm hk odd color p (x := b) (y := a) um vm vu.symm
      (fun eq => rc br (eq ▸ ac)) ub va (short (by omega)) dis
      (mem_union_right _ br) (mem_union_left _ ac) (Or.inl br)
  by_cases vr : sees v
  · obtain ⟨b,br,vb⟩ := vr
    have d1 := one v vm ⟨b,br,vb⟩
    obtain ⟨a,ac,ua⟩ := simple du ur
    exact bipartite_tetragonal_heavy_ends hm hk odd color p (x := a) (y := b) um vm vu.symm
      (fun eq => rc br (eq ▸ ac)) ua vb (short (by omega)) dis
      (mem_union_left _ ac) (mem_union_right _ br) (Or.inr br)
  rcases top with bigU|bigV
  · have rev : Admissible (Through G v u (M : Set V)) (k-s-1) := by
      obtain ⟨a,d,step,E⟩ := ext
      refine ⟨a,d,step,fun i hi => ?_⟩
      obtain ⟨q,hq,lq,S⟩ := E i hi
      refine ⟨q.reverse,hq.reverse,by simpa using lq,fun w hw => ?_⟩
      rcases S w (by simpa using hw) with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    exact bipartite_tetragonal_high_pair odd mk pos room color p vu sp vm um
      ((only v vr) ▸ sv) ((only u ur) ▸ bigU) rev
  · exact bipartite_tetragonal_high_pair odd mk pos room color p vu.symm sp um vm
      ((only u ur) ▸ su) ((only v vr) ▸ bigV) ext

end DeanReduction

namespace DeanReduction
open SimpleGraph DeanPolygons DeanProgressions DeanSeparations DeanWeak

theorem odd_bipartite_core_requires_attachment (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool)
    (hm : 3 ≤ m) (mk : m < k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (miss : ¬ ∃ z ∈ G.cycleLengths, k ∣ z) :
    ∃ v ∉ vertexSet f (2*m), k ≤ G.degree v ∧ min 2 (m-2) <
      (G.neighborFinset v ∩ (Finset.range (2*m)).image f).card := by
  classical
  obtain ⟨r,high⟩ := second_degree G weak
  by_contra! limited
  apply miss
  apply bipartite_tetragonal_core_except (Or.inl hk) ho hm mk
    (fun j hj => rooted j hj) (L := min 2 (m-2))
    (by omega) (by omega) (by omega) weak color p r high (Or.inr (by omega))
  intro v vo vr
  exact limited v vo (high v vr)

theorem odd_optimal_core_exterior_cases (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool)
    (hm : 3 ≤ m) (mk : m<k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) (miss : ¬ ∃ z ∈ G.cycleLengths, k ∣ z) :
    let C := (Finset.range (2*m)).image f
    let R := (Finset.univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
    (∃ v ∉ C ∪ R, k ≤ G.degree v ∧ 3 ≤ (G.neighborFinset v ∩ C).card) ∨
    (∃ u ∈ R, k ≤ G.degree u ∧ ∃ w ∉ C ∪ R, G.Adj u w) := by
  classical
  let C := (Finset.range (2*m)).image f
  let R := (Finset.univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  have memC (v : V) : v ∈ C ↔ v ∈ vertexSet f (2*m) := by simp [C,vertexSet]
  have memR (v : V) : v ∈ R ↔ v ∉ C ∧ m-1 ≤ (G.neighborFinset v ∩ C).card := by simp [R]
  change (∃ v ∉ C ∪ R, k ≤ G.degree v ∧ 3 ≤ (G.neighborFinset v ∩ C).card) ∨
    (∃ u ∈ R, k ≤ G.degree u ∧ ∃ w ∉ C ∪ R, G.Adj u w)
  obtain ⟨u,uo,deg,loss⟩ := odd_bipartite_core_requires_attachment rooted hk ho weak color hm mk p miss
  change min 2 (m-2) < (G.neighborFinset u ∩ C).card at loss
  have uc : u ∉ C := fun c => uo ((memC _).mp c)
  by_cases heavy : u ∈ R
  · right
    have outside : ∃ w ∉ C, G.Adj u w := by
      by_contra! none
      have sub : G.neighborFinset u ⊆ G.neighborFinset u ∩ C := by
        intro w hw
        exact Finset.mem_inter.mpr ⟨hw,by by_contra wo; exact none w wo ((G.mem_neighborFinset _ _).mp hw)⟩
      have b := (Finset.card_le_card sub).trans (tetragonal_neighbor_bound p.boundary color u)
      rw [card_neighborFinset_eq_degree] at b
      omega
    obtain ⟨w,wc,e⟩ := outside
    have no := no_core_neighbors_beside_heavy hm p color maximum uo (fun h => wc ((memC _).mpr h)) e ((memR _).mp heavy).2
    have wr : w ∉ R := by
      intro h
      have bound := ((memR _).mp h).2
      obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w ∩ C).card)
      obtain ⟨edge,c⟩ := Finset.mem_inter.mp hz
      obtain ⟨i,hi,rfl⟩ := (memC _).mp c
      exact no _ hi ((G.mem_neighborFinset _ _).mp edge)
    exact ⟨u,heavy,deg,w,by simpa using And.intro wc wr,e⟩
  · left
    have b : ¬ m-1 ≤ (G.neighborFinset u ∩ C).card := fun h => heavy ((memR _).mpr ⟨uc,h⟩)
    exact ⟨u,by simpa using And.intro uc heavy,deg,by omega⟩

theorem no_large_optimal_core_counterexample (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k m : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (color : G.Coloring Bool)
    (hm : 5 ≤ m) (mk : m<k) {f : ℕ → V} (p : EarPolygon G 2 (2*m) f)
    (maximum : ∀ g, ¬ EarPolygon G 2 (2*m+2) g) (miss : ¬ ∃ z ∈ G.cycleLengths, k ∣ z) :
    False := by
  classical
  let C := (Finset.range (2*m)).image f
  let R := (Finset.univ \ C).filter (fun v => m-1 ≤ (G.neighborFinset v ∩ C).card)
  let X := C ∪ R
  let U := Finset.univ \ X
  have paths (j : ℕ) (hj : 5 ≤ j) : RootedPathTheorem j := rooted j hj
  have memU (v : V) : v ∈ U ↔ v ∉ X := by simp [U]
  obtain ⟨one,cap⟩ := tetragonal_enlarged_core_bounds (by omega : 3 ≤ m) p color maximum
  have ord := p.order_le
  have two := two_connected G weak
  have minimum (w : V) : 2 ≤ G.degree w := two_le_degree (by omega) two w
  have select : ∃ w ∉ X, (3 ≤ (G.neighborFinset w ∩ X).card ∧ k ≤ G.degree w) ∨
      (∃ a ∈ R, G.Adj a w) := by
    rcases odd_optimal_core_exterior_cases rooted hk ho weak color (by omega) mk p maximum miss with
      ⟨w,wo,d,loss⟩|⟨a,ar,_,w,wo,aw⟩
    · exact ⟨w,wo,Or.inl ⟨loss.trans (Finset.card_le_card (Finset.inter_subset_inter_left
        (show C ⊆ X from Finset.subset_union_left))),d⟩⟩
    · exact ⟨w,wo,Or.inr ⟨a,ar,aw⟩⟩
  obtain ⟨w,wo,kind⟩ := select
  have wu := (memU _).mpr wo
  let M := DeanBlocks.compIn G U w
  have wm : w ∈ M := DeanBlocks.self_mem_compIn wu
  have out (v : V) (vm : v ∈ M) : v ∉ X := (memU _).mp (DeanBlocks.compIn_subset vm)
  have bd (v : V) (vm : v ∈ M) (y : V) (ym : y ∉ M) (e : G.Adj v y) : y ∈ X :=
    by by_contra yo; exact DeanBlocks.compIn_no_edge_out vm ((memU _).mpr yo) ym e
  have big : 2 ≤ M.card := by
    by_contra! tiny
    have sub : G.neighborFinset w ⊆ G.neighborFinset w ∩ X := by
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp hy
      exact Finset.mem_inter.mpr ⟨hy,bd w wm y (fun ym => e.ne (Finset.card_le_one.mp (by omega) _ wm _ ym)) e⟩
    have b := Finset.card_le_card sub
    rw [card_neighborFinset_eq_degree] at b
    rcases kind with ⟨_,deg⟩|⟨a,ar,aw⟩
    · have h : (G.neighborFinset w ∩ X).card ≤ m-2 := cap w wo
      omega
    · have h : (G.neighborFinset w ∩ X).card ≤ 1 := one a ar w (fun c => wo (Finset.mem_union_left _ c)) aw
      have := minimum w
      omega
  obtain ⟨r,high⟩ := second_degree G weak
  have con := DeanBlocks.connected_induce_compIn (G := G) wu
  have sep : Disjoint M X := Finset.disjoint_left.mpr out
  have highLoss : ∃ z ∈ M, 3 ≤ (G.neighborFinset z ∩ X).card := by
    by_contra! low
    rcases kind with ⟨h,_⟩|⟨a,ar,aw⟩
    · have := low w wm
      omega
    · apply miss (bipartite_tetragonal_component_meeting_heavy hm hk ho paths weak color p maximum M r high
        big con sep bd (fun v vm _ => by have := low v vm; change (G.neighborFinset v ∩ X).card ≤ 2; omega)
        ⟨w,wm,a,ar,aw.symm⟩)
  have result := bipartite_tetragonal_high_component hm mk hk ho weak color p M big con r high paths
    sep bd (fun v vm => cap v (out v vm)) (fun v vm ⟨a,ar,va⟩ =>
      one a ar v (fun c => out v vm (Finset.mem_union_left _ c)) va.symm) highLoss
  exact miss result

theorem bipartite_square_remainder_of_rooted
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j) :
    ∀ k, 7 ≤ k → Odd k → ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsWeak G k → G.Coloring Bool → (∃ f, EarPolygon G 2 6 f) → ∃ n ∈ G.cycleLengths, k ∣ n := by
  intro k hk ho V _ _ G _ weak color six
  classical
  obtain ⟨seed,seedP⟩ := six
  let E (m : ℕ) := ∃ f, EarPolygon G 2 (2*m) f
  have base : E 3 := ⟨seed,seedP⟩
  let m := Nat.findGreatest E k
  have hm : 3 ≤ m := Nat.le_findGreatest (P := E) (by omega) base
  obtain ⟨f,p⟩ := (Nat.findGreatest_spec (P := E) (by omega : 3 ≤ k) base : E m)
  by_contra miss
  have mk : m<k := by
    by_contra! large
    exact miss ⟨2*k,p.contains_cycle (Or.inr rfl) (by omega) (by omega) (by omega),by simp⟩
  have maximum (g : ℕ → V) (q : EarPolygon G 2 (2*m+2) g) : False := by
    have larger : E (m+1) := ⟨g,(show 2*m+2=2*(m+1) by omega) ▸ q⟩
    have b : m+1 ≤ m := Nat.le_findGreatest (P := E) (by omega : m+1 ≤ k) larger
    omega
  by_cases big : 5 ≤ m
  · exact no_large_optimal_core_counterexample rooted hk ho weak color big mk p maximum miss
  rcases odd_optimal_core_exterior_cases rooted hk ho weak color hm mk p maximum miss with
    ⟨v,vo,_,degree⟩|⟨z,zr,_,w,wo,zw⟩
  · let C := (Finset.range (2*m)).image f
    have vc : v ∉ C := fun h => vo (Finset.mem_union_left _ h)
    have h : ¬ m-1 ≤ (G.neighborFinset v ∩ C).card := fun h =>
      vo (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,vc⟩,h⟩))
    change 3 ≤ (G.neighborFinset v ∩ C).card at degree
    omega
  · exact miss (small_optimal_tetragonal_core hk ho hm (by omega)
      (fun j hj => rooted j hj) weak color p maximum zr wo zw)

theorem odd_weak_triangle_of_rooted
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k)
    (triangle : 3 ∈ G.cycleLengths) : ∃ m ∈ G.cycleLengths, k ∣ m := by
  classical
  have paths (j : ℕ) (hj : 5 ≤ j) : RootedPathTheorem j := rooted j hj
  have four : 4 ≤ Fintype.card V := by
    rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
    · exact h.1
    · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
  obtain ⟨r,high⟩ := second_degree G weak
  obtain ⟨v,_,vr⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {r}) (t := Finset.univ) (by simp; omega)
  have dg := high v (by simpa using vr)
  have size := G.degree_lt_card_verts v
  by_contra miss
  obtain ⟨n,f,p,hn,nk,maximum⟩ := trigonal_core_of_no_divisible (by omega : 3 ≤ k) triangle miss
  by_cases little : n<5
  · exact miss (weak_triangle_no_five hk paths weak (by omega) triangle
      (fun g h => by have := maximum _ g h; omega))
  have parity := Nat.odd_iff.mp ho
  by_cases reduced : 5 ≤ k-n/2 ∨ ∀ w ∉ vertexSet f n, w ≠ r →
    (G.neighborFinset w ∩ (Finset.range n).image f).card ≤ k-5
  · exact miss (weak_trigonal_large_core hk p (by omega) nk
      (fun g h => by have := maximum _ g h; omega) paths r high (two_connected G weak) reduced ho)
  · push Not at reduced
    obtain ⟨cut,w,fresh,wr,many⟩ := reduced
    obtain rfl : k=7 := by omega
    obtain rfl : n=6 := by omega
    have eq : ((Finset.range 6).filter (fun i => G.Adj w (f i))).image f =
        G.neighborFinset w ∩ (Finset.range 6).image f := by
      ext v
      simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_inter,mem_neighborFinset]
      constructor
      · rintro ⟨i,⟨hi,e⟩,rfl⟩
        exact ⟨e,i,hi,rfl⟩
      · rintro ⟨e,i,hi,rfl⟩
        exact ⟨i,⟨hi,e⟩,rfl⟩
    have b := maximal_trigonal_neighbors p (fun g h => by have := maximum _ g h; omega) fresh
    have le := Finset.card_image_le (f := f) (s := (Finset.range 6).filter (fun i => G.Adj w (f i)))
    rw [eq] at le
    exact miss (weak_six_saturated p (fun g h => by have := maximum _ g h; omega)
      paths r high (two_connected G weak) fresh wr (by omega))

theorem odd_nonbipartite_weak_of_rooted
    (rooted : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 7 ≤ k) (ho : Odd k) (weak : IsWeak G k) (nonbip : ¬ Nonempty (G.Coloring Bool)) :
    ∃ m ∈ G.cycleLengths, k ∣ m := by
  by_cases triangle : 3 ∈ G.cycleLengths
  · exact odd_weak_triangle_of_rooted rooted G hk ho weak triangle
  have two := two_connected G weak
  rcases coloring_or_odd_cycle two.1 with bip|⟨x,p,hp,odd⟩
  · exact (nonbip bip).elim
  obtain ⟨r,high⟩ := second_degree G weak
  have size : 3 ≤ Fintype.card V := by
    rcases weak with ⟨h,_⟩|⟨z,a,b,_,_,h,_⟩
    · exact (by decide : 3 ≤ 4).trans h.1
    · exact (by decide : 3 ≤ 4).trans (h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective))
  apply divisible_of_odd_admissible ho
  exact DeanShortest.triangle_free_odd_degree_two hk ⟨p.length,⟨x,p,hp,rfl⟩,odd⟩ triangle
    (fun j _ hj => rooted (k-j) (by omega)) r (two_le_degree size two r) high two

theorem odd_weak_from_paths
    (paths : ∀ j, 5 ≤ j → RootedPathTheorem j)
    {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 7 ≤ k) (ho : Odd k)
    (G : SimpleGraph V) [DecidableRel G.Adj] (weak : IsWeak G k) :
    ∃ n ∈ G.cycleLengths, k ∣ n := by
  classical
  by_cases bip : Nonempty (G.Coloring Bool)
  · obtain ⟨color⟩ := bip
    by_cases square : 4 ∈ G.cycleLengths
    · by_cases six : ∃ f, EarPolygon G 2 6 f
      · exact bipartite_square_remainder_of_rooted paths k hk ho G weak color six
      · exact odd_weak_square_no_six hk ho (paths _ (by omega)) weak color square
          (fun f p => six ⟨f,p⟩)
    obtain ⟨r,high⟩ := second_degree G weak
    have two := two_connected G weak
    have four : 4 ≤ Fintype.card V := by
      rcases weak with ⟨h,_⟩|⟨z,x,y,_,_,h,_⟩
      · exact h.1
      · exact h.1.trans (Fintype.card_le_of_injective (fun w : Without z => w.val) Subtype.val_injective)
    exact divisible_of_odd_admissible ho (DeanShortest.admissible_square_free_degree_two G color
      square hk (paths _ (by omega)) r high (two_le_degree (by omega) two) two)
  · exact odd_nonbipartite_weak_of_rooted paths G hk ho weak bip

end DeanReduction

open SimpleGraph DeanSeparations DeanProgressions

theorem edge_bridge {V : Type} (H : SimpleGraph V) {x y : V} (xy : x ≠ y) :
    H ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = addEdge H x y := by
  ext a b
  change (H.Adj a b ∨ (SimpleGraph.edge x y).Adj a b) ↔
    H.Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x)))
  rw [SimpleGraph.edge_adj]
  grind

theorem deanOdd : OMA.R_Arxiv_2605_02731_dean_conjecture_R1_H3_R1.H4 := by
  intro h
  have paths (k : ℕ) (hk : 5 ≤ k) : RootedPathTheorem k := by
    intro V _ _ H _ x y xy sz con cut high
    rw [← edge_bridge H xy] at con cut
    obtain ⟨a,d,hd,run⟩ := h k hk H x y xy sz con cut high
    refine ⟨a,d,hd,fun i hi => ?_⟩
    obtain ⟨p,hp,len⟩ := run i hi
    exact ⟨p,hp,len,by simp⟩
  apply DeanReduction.odd_target_of_weak (fun k hk _ => paths k (by omega))
  intro V _ _ k hk ho G _ hw
  exact DeanReduction.odd_weak_from_paths paths hk ho G hw
