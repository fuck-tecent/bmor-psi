import Mathlib
import Conjectures.PaperProblems.FusibleGapRenormalization.Core

-- 模块 Pilot.Precision





namespace Pilot.Digit
open Pilot.Exchange
variable {x y t : Rat}

theorem wall_limit (mx : Model x) : Limit Model (x+1) := by
  intro r lt
  obtain ⟨k,a⟩ := model_dyadic mx
  obtain ⟨d,kd,h⟩ := fine_bit (show 0 < x+1-r by grind only) k
  have := bit_pos d
  exact ⟨_,one_bit_below mx (a.finer kd),by grind only,by grind only⟩

theorem Cell.left_mem (B : Cell) : Model B.left := by
  exact one_bit_below B.g.1.1
    ((B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1)) |>.finer B.kd)

theorem Cell.left_limit (B : Cell) : Limit Model B.left := by
  have h := B.kd
  by_cases eq : B.d = B.k+1
  · rw [show B.left = B.base+1 by unfold left top; rw [eq]; grind only]
    exact wall_limit B.base_mem
  have ge : B.k+1 ≤ B.d-1 := by omega
  have twice : bit B.d + bit B.d = bit (B.d-1) := by
    simpa only [show B.d-1+1 = B.d by omega] using bit_twice (B.d-1)
  intro r lt
  unfold left at lt ⊢
  obtain ⟨j,dj,small⟩ := fine_bit (show 0 < B.top-bit B.d-r by grind only) B.d
  have := bit_pos j
  have := bit_mono dj
  have := bit_twice j
  have ax := B.g.2.finer (show B.k ≤ B.d-1 by omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have m := (block_test B.g.1 ax (ay.finer ge) (bit_pos j) (by grind only)).mpr
    (one_bit_below B.base_mem (B.g.2.finer (by omega)))
  unfold top at *
  refine ⟨_,m,?_,?_⟩ <;> grind

theorem has_pred (iso : Isolated Model x) (pos : 0 < x) :
    ∃ y, Succ y x := by
  apply Classical.byContradiction
  intro no
  apply iso.2
  intro r lt
  by_cases h : 0 ≤ r
  · obtain ⟨y,my,yr,best⟩ := modelFloor h
    apply Classical.byContradiction
    intro skip
    refine no ⟨y,iso.1,my,by grind only,?_⟩
    intro z mz zx
    apply best _ mz
    by_cases rz : r < z
    · exact False.elim (skip ⟨z,mz,rz,zx⟩)
    · grind only
  · exact ⟨0,zero_model,by grind only,pos⟩

theorem Cell.transfer (B : Cell) (hx : B.Contains x) (s : Succ y x) :
    B.Contains y ∧ Succ (A y) (A x) ∧ A x-A y = 2*(x-y) := by
  have yx := s.2.2.1
  have lt : B.left < x := by
    have ne : B.left ≠ x := fun eq => pred_not_limit s.2 (eq ▸ B.left_limit)
    have := hx.1
    grind only
  have hy : B.Contains y := ⟨s.2.2.2 _ B.left_mem lt,by have := hx.2; grind only⟩
  refine ⟨hy,?_,?_⟩
  · refine ⟨child_mem s.1,child_mem s.2.1,?_,?_⟩
    · rw [A_on B hy,A_on B hx]; unfold child; grind only
    intro z mz zx
    rw [A_on B hx] at zx
    rw [A_on B hy]
    by_cases a : B.child y < z
    · let r := (z+1+B.fixed)/2
      have eq : B.child r = z := by unfold child r; grind
      have yr : y < r := by unfold child at eq a; grind only
      have rx : r < x := by unfold child at eq zx; grind only
      have hr : B.Contains r :=
        ⟨by have := hy.1; grind only,by have := hx.2; grind only⟩
      have mr := (B.affine hr).mpr (eq.symm ▸ mz)
      have := s.2.2.2 _ mr rx
      grind only
    · grind only
  · rw [A_on B hx,A_on B hy]; unfold child; grind only

noncomputable def exponent (x : Rat) : Nat := by
  classical
  exact if h : Model x then Classical.choose (gap_exists h) else 0

theorem gap_exp (mx : Model x) : Gap x (exponent x) := by
  unfold exponent
  rw [dite_eq_left mx]
  exact Classical.choose_spec (gap_exists mx)

theorem incoming (s : Succ y x) : x-y = bit (exponent x) := by
  obtain ⟨k,g,eq⟩ := s.gap
  have h : Gap x (k+1) := eq.symm ▸ g.halve
  rw [(gap_exp s.1).unique h]
  grind only

theorem exponent_zero : exponent 0 = 0 := by
  have g : Gap 0 0 := by
    have twice := bit_twice 0
    rw [show bit 0 = 1 by rfl] at twice
    refine ⟨⟨?_,?_⟩,OnMesh.integer 0 0⟩
    · exact (first_unit (by grind only)).mpr ⟨1,by grind only⟩
    · have p := first_pred 0
      rwa [show 1-bit 0 = 0 by rw [bit]; grind only,show 1-bit (0+1) = 0+bit (0+1) by grind only] at p
  exact (gap_exp zero_model).unique g

theorem modelPrecision : Precision Model A exponent where
  zero := exponent_zero
  step := by
    intro p iso pos
    obtain ⟨y,s⟩ := has_pred iso pos
    have e := incoming s
    have pre : Pred Model p (p-bit (exponent p)) := by
      rw [show p-bit (exponent p) = y by grind only]
      exact s.2
    by_cases h : 1 ≤ p
    · obtain ⟨B,hp⟩ := Cell.exists_cell h
      obtain ⟨_,sa,eq⟩ := B.transfer hp s
      have := incoming sa
      have := bit_twice (exponent (A p))
      exact ⟨⟨sa.1,pred_not_limit sa.2⟩,bit_inj (by grind only),pre⟩
    have lt : p < 1 := by grind only
    obtain ⟨j,ej⟩ := (first_unit lt).mp iso.1
    cases j with
    | zero => rw [bit] at ej; grind only
    | succ j =>
      have := bit_twice j
      have a : A p = 1-bit j := by rw [A_small lt pos]; grind only
      have sp : Succ (A p) p := by
        refine ⟨iso.1,?_⟩
        rw [a,ej]
        exact first_pred j
      obtain ⟨i,g,eq⟩ := sp.gap
      have ei := (gap_exp (child_mem iso.1)).unique g
      have ep := (gap_exp iso.1).unique (show Gap p (i+1) by rw [eq]; exact g.halve)
      refine ⟨⟨child_mem iso.1,?_⟩,by omega,pre⟩
      rw [a]
      cases j with
      | zero =>
        rw [bit,show (1:Rat)-1=0 by grind only]
        intro lim
        obtain ⟨z,mz,_,_⟩ := lim (-1) (by decide)
        have := nonneg mz
        grind only
      | succ j => exact pred_not_limit (first_pred j)

end Pilot.Digit

-- 模块 Pilot.Application



namespace Pilot.Digit
open Pilot.Exchange
variable {r u v : Rat}

theorem Cell.fixed_data (B : Cell) :
    Isolated Model B.fixed ∧ exponent B.fixed = B.d ∧
    NextLimit Model B.base (B.fixed + bit (exponent B.fixed)) := by
  have kd := B.kd
  let j := B.d-(B.k+1)
  have dj : B.k+(j+1) = B.d := by unfold j; omega
  have f : chain B.base B.k (j+1) = B.fixed := by unfold chain Cell.fixed; rw [dj]
  have s := B.g.chain_succ j
  have g := B.g.chain_gap (j+1)
  rw [f] at s
  rw [f,dj] at g
  have e := (gap_exp B.fixed_mem).unique g
  refine ⟨⟨B.fixed_mem,pred_not_limit s.2⟩,e,?_⟩
  rw [e,show B.fixed + bit B.d = B.base+bit B.k by unfold fixed; grind only]
  exact B.g.nextLimit

theorem limit_ge_one (lim : Limit Model u) : 1 ≤ u := by
  by_cases h : u < 1
  · obtain ⟨j,e⟩ := (first_unit h).mp (modelClosed lim)
    rw [e] at lim
    cases j with
    | zero =>
      rw [bit] at lim
      obtain ⟨z,mz,_,_⟩ := lim (-1) (by grind only)
      have := nonneg mz
      grind only
    | succ j => exact False.elim (pred_not_limit (first_pred j) lim)
  · grind only

theorem small_fusion (s : Split Model r u v) (ord : u ≤ v) (le : r ≤ 1) :
    Model r := by
  obtain ⟨mu,mv,uv,vu,eq⟩ := s
  by_cases h : r = 1
  · rw [h]; exact integer_model 1
  have z : u = 0 := by
    obtain ⟨j,e⟩ := (first_unit (show u < 1 by grind only)).mp mu
    cases j with
    | zero => rw [bit] at e; grind only
    | succ j =>
      have := bit_mono (show 0+1 ≤ j+1 by omega)
      have b := bit_twice 0
      rw [show bit 0 = 1 by rfl] at b
      grind only
  obtain ⟨j,e⟩ := (first_unit (show v < 1 by grind only)).mp mv
  have := bit_twice j
  exact (first_unit (by grind only)).mpr ⟨j+1,by grind only⟩

theorem missing_cell (H : Minimal Model r u v) :
    ∃ B : Cell, B.Contains r ∧ B.left < r ∧ ¬ Model (A r) ∧ B.base < u := by
  have big : 1 < r := by
    by_cases h : r ≤ 1
    · exact False.elim (H.missing (small_fusion H.pair H.ordered h))
    · grind only
  obtain ⟨B,hr⟩ := Cell.exists_cell (show 1 ≤ r by grind only)
  have ne : B.left ≠ r := fun e => H.missing (e ▸ B.left_mem)
  have := hr.1
  have := (B.bounds hr).1
  have := H.pair.2.2.2.1
  have := H.pair.2.2.2.2
  refine ⟨B,hr,by grind only,?_,by grind only⟩
  rw [A_on B hr]
  exact fun h => H.missing ((B.affine hr).mpr h)

theorem concreteExchange (H : Minimal Model r u v) (B : Cell)
    (hr : B.Contains r) (cutoff : B.base + bit B.k < u) :
    ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
      (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit (D.d+1) < bit (exponent u) := by
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have nx := B.g.nextLimit
  have := limit_ge_one nx.2.2.1
  have := H.ordered
  obtain ⟨D,hv⟩ := Cell.exists_cell (show 1 ≤ v by grind only)
  have upper : v < B.base+1 := by
    have := (B.bounds hr).2
    unfold Cell.top at this
    have := H.pair.2.2.2.2
    have := bit_twice B.k
    grind only
  have right : Split Model v D.fixed (D.child v) := by
    have := (D.strict hv).1
    exact ⟨D.fixed_mem,(D.affine hv).mp H.pair.2.1,by grind only,
      (D.strict hv).2,by unfold Cell.child; grind only⟩
  obtain ⟨ib,e,nz⟩ := D.fixed_data
  obtain ⟨lt,paths,bound⟩ := intervalExchange modelBlocks modelPrecision H iu ib
    D.fixed_pos right (D.strict hv).1 (D.bounds hv).1 upper cutoff nx nz
  rw [e] at bound
  have := bit_twice D.d
  exact ⟨D,hv,lt,paths,by grind⟩



theorem choices (H : Minimal Model r u v) :
    ∃ B : Cell, B.Contains r ∧ B.left < r ∧ ¬ Model (A r) ∧
     ((∃ j, u = chain B.base B.k (j+1) ∧ B.k+(j+1) ≠ B.d) ∨
      (B.base + bit B.k < u ∧ ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
       (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit (D.d+1) < bit (exponent u))) := by
  obtain ⟨B,hr,lt,bad,lo⟩ := missing_cell H
  refine ⟨B,hr,lt,bad,?_⟩
  by_cases cut : B.base + bit B.k < u
  · exact .inr ⟨cut,concreteExchange H B hr cut⟩
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have ne : B.base+bit B.k ≠ u := fun e => iu.2 (e ▸ B.g.nextLimit.2.2.1)
  obtain ⟨j,eq⟩ := B.g.exhaust iu.1 (by grind only) (by grind only)
  cases j with
  | zero => rw [chain_zero] at eq; grind only
  | succ j =>
    refine .inl ⟨j,eq,?_⟩
    intro same
    unfold chain at eq
    rw [same] at eq
    have e := H.pair.2.2.2.2
    have av : A r = v := by rw [A_on B hr]; unfold Cell.child Cell.fixed; grind only
    exact bad (av.symm ▸ H.pair.2.1)

end Pilot.Digit

-- 模块 Pilot.Target





namespace Pilot
open Digit Exchange

def HasGap (S : Rat → Prop) (x m : Rat) : Prop :=
  S x ∧ 0 < m ∧ S (x+m) ∧ ∀ y, S y → x < y → x+m ≤ y


def Steps (S : Rat → Prop) (x : Rat) : Nat → Rat → Prop
  | 0, a => S x ∧ a = x
  | n+1, a => ∃ b, Steps S x n b ∧ S a ∧ Pred S a b

theorem Steps.unique {S : Rat → Prop} {x a b : Rat} {n : Nat}
    (h : Steps S x n a) (g : Steps S x n b) : a = b := by
  induction n generalizing a b with
  | zero => rw [Steps] at h g; exact h.2.trans g.2.symm
  | succ n ih =>
    rw [Steps] at h g
    obtain ⟨i,hi,ma,_,ia,bestA⟩ := h
    obtain ⟨j,hj,mb,_,jb,bestB⟩ := g
    have := ih hi hj
    by_cases lt : a < b
    · have := bestB _ ma lt; grind only
    by_cases gt : b < a
    · have := bestA _ mb gt; grind only
    grind only



theorem chain_steps {S : Rat → Prop} {x : Rat} {k : Nat} (g : Gap x k)
    (incl : ∀ {t}, Model t → S t) (low : ∀ t, S t → t < x+1 → Model t)
    (n : Nat) : Steps S x n (chain x k n) := by
  induction n with
  | zero => rw [Steps]; exact ⟨incl g.1.2.1,chain_zero⟩
  | succ n ih =>
    rw [Steps]
    have s := g.chain_succ n
    refine ⟨_,ih,incl s.1,incl s.2.1,s.2.2.1,?_⟩
    intro y sy lt
    apply s.2.2.2 _ _ lt
    apply low _ sy
    have a := bit_mono (Nat.zero_le k)
    rw [bit] at a
    have := bit_pos (k+(n+1))
    unfold chain at lt
    grind only

def Prescribed (S : Rat → Prop) : Prop :=
  ∀ x m, HasGap S x m → ∀ (j : Nat) (r : Rat), S r →
    let w := m / (2:Rat)^j
    x+1+m-w ≤ r → r < x+1+m-w/2 →
      ∃ a z, Steps S x (j+1) a ∧ Split S r a z ∧ x+1-w ≤ z ∧ z < x+1

def Conjecture71 : Prop := Prescribed Fusible

theorem width (k j : Nat) :
    bit (k+1) / (2:Rat)^j = bit (k+(j+1)) := by
  have h := chain_formula 0 k j
  unfold chain at h
  have := bit_twice k
  grind only

theorem model_prescribed : Prescribed Model := by
  intro x m gm j r mr w lo hi
  obtain ⟨k,g⟩ := gap_exists gm.1
  have em : m = bit (k+1) := by
    have := g.1.le gm.2.2.1 (by have := gm.2.1; grind only)
    have := gm.2.2.2 _ g.1.1 g.1.2.2.1
    grind only
  let B : Cell := ⟨x,k,k+(j+1),g,by omega⟩
  have ew : w = bit B.d := by unfold w; rw [em]; exact width k j
  have et : B.top = x+1+m := by change x+bit (k+1)+1 = _; grind only
  have ef : B.fixed = x+2*m-w := by
    change x+bit k-bit B.d = _
    have := bit_twice k
    grind only
  have h : B.Contains r := by
    have := bit_twice B.d
    unfold Cell.Contains Cell.left Cell.edge
    grind
  have range := B.range h
  change x+1-bit B.d ≤ B.child r ∧ B.child r < x+1 at range
  have := B.strict h
  have steps : Steps Model x (j+1) B.fixed := by
    rw [ef,em]
    have wdef : w = bit (k+1) / (2:Rat)^j := by unfold w; rw [em]
    rw [wdef,← chain_formula]
    exact chain_steps g (fun h => h) (fun _ h _ => h) _
  exact ⟨B.fixed,B.child r,steps,⟨B.fixed_mem,(B.affine h).mp mr,by grind only,this.2,
    by unfold Cell.child; grind only⟩,by grind only⟩

theorem conjecture_of_closure (closed : ClosedUnderFusion Model) : Conjecture71 := by
  have eq : Model = Fusible := funext fun x => propext (model_eq_iff_closure.mpr closed x)
  unfold Conjecture71
  rw [← eq]
  exact model_prescribed

theorem closure_of_conjecture (wo : OrderedSet Fusible) (c : Conjecture71) :
    ClosedUnderFusion Model := by
  apply Classical.byContradiction
  intro bad
  have ex : ∃ r, Fusible r ∧ ¬ Model r := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply model_eq_iff_closure.mp
    intro t
    exact ⟨model_subset_fusible,fun ft => Classical.byContradiction (fun nt => no ⟨t,ft,nt⟩)⟩
  obtain ⟨r,fr,nr,least⟩ := wo (fun t => ¬ Model t) ex
  have lower : ∀ z, Fusible z → z < r → Model z := by
    intro z fz lt
    apply Classical.byContradiction
    intro nz
    have := least z fz nz
    grind only
  have big : 1 < r := by
    by_cases le : r ≤ 1
    · apply False.elim
      apply nr
      have repr : ∀ t, Fusible t → t = 0 ∨ ∃ a b, Split Fusible t a b := by
        intro t ft
        cases ft with
        | zero => exact .inl rfl
        | fuse a b fa fb ab ba => exact .inr ⟨a,b,fa,fb,ab,ba,by grind⟩
      rcases repr r fr with h | ⟨a,b,fa,fb,ab,ba,e⟩
      · rw [h]; exact zero_model
      have ma := lower _ fa (by grind only)
      have mb := lower _ fb (by grind only)
      by_cases h : a ≤ b
      · exact small_fusion ⟨ma,mb,ab,ba,e⟩ h le
      · exact small_fusion (u := b) (v := a) ⟨mb,ma,ba,ab,by grind only⟩ (by grind only) le
    · grind only
  obtain ⟨B,h⟩ := Cell.exists_cell (show 1 ≤ r by grind only)
  have low := (B.bounds h).1
  have gm : HasGap Fusible B.base (bit (B.k+1)) := by
    refine ⟨model_subset_fusible B.base_mem,bit_pos _,model_subset_fusible B.g.1.1,?_⟩
    intro y fy hy
    by_cases lt : y < r
    · exact B.g.1.le (lower _ fy lt) hy
    · have a := bit_mono (Nat.zero_le (B.k+1))
      rw [bit] at a
      grind only
  let j := B.d-(B.k+1)
  have ew : bit (B.k+1) / (2:Rat)^j = bit B.d := by
    rw [width,show B.k+(j+1) = B.d by unfold j; have := B.kd; omega]
  have ht := h
  unfold Cell.Contains Cell.left Cell.edge Cell.top at ht
  have := bit_twice B.d
  obtain ⟨a,z,sa,sz,_,zu⟩ := c _ _ gm j r fr (by grind only) (by grind)
  have mz := lower z sz.2.1 (by grind only)
  have eq := sz.2.2.2.2
  have steps := chain_steps (S := Fusible) B.g model_subset_fusible
    (fun t ft lt => lower _ ft (by grind only)) (j+1)
  have ea := sa.unique steps
  rw [chain_formula,ew] at ea
  have := bit_twice B.k
  have ez : B.child r = z := by unfold Cell.child Cell.fixed; grind only
  exact nr ((B.affine h).mpr (ez.symm ▸ mz))

theorem conjecture_iff_closure :
    Conjecture71 ↔ ClosedUnderFusion Model :=
  ⟨closure_of_conjecture fusibleOrdered,conjecture_of_closure⟩

end Pilot

-- 模块 Pilot.Meek



namespace Pilot
open Digit Exchange



def Allowed (S : Rat → Prop) (r a z : Rat) : Prop :=
  ∃ x m, HasGap S x m ∧ ∃ j : Nat,
    let w := m/(2:Rat)^j
    x+1+m-w ≤ r ∧ r < x+1+m-w/2 ∧ Steps S x (j+1) a ∧
    x+1-w ≤ z ∧ z < x+1 ∧ (a-z).abs < 1 ∧ r = (a+z+1)/2


inductive Meek : Rat → Prop where
  | base (j : Nat) : Meek (1-bit j)
  | join {r a z} : Meek a → Meek z → Allowed Fusible r a z → Meek r

theorem meek_fusible {r : Rat} (h : Meek r) : Fusible r := by
  induction h with
  | base j =>
    exact model_subset_fusible ((first_unit (by have := bit_pos j; grind only)).mpr ⟨j,rfl⟩)
  | @join r a z _ _ h ia iz =>
    obtain ⟨x,m,g,j,_,_,_,_,_,lt,e⟩ := h
    have leg : a < z+1 ∧ z < a+1 := by
      by_cases s : 0 ≤ a-z
      · rw [Rat.abs_of_nonneg s] at lt; grind only
      · rw [Rat.abs_of_nonpos (show a-z ≤ 0 by grind only)] at lt; grind only
    rw [e]
    exact .fuse a z ia iz leg.1 leg.2



theorem equality_by_initial_segment (closed : ClosedUnderFusion Model)
    {X S : Rat → Prop} (xs : ∀ t, X t → S t) (sf : ∀ t, S t → Fusible t)
    (base : ∀ j, X (1-bit j))
    (build : ∀ r a z, X a → X z → Allowed S r a z → X r) :
    ∀ r, Model r ↔ X r := by
  have eq := model_eq_iff_closure.mpr closed
  have sm : ∀ t, S t → Model t := fun t h => (eq t).mpr (sf t h)
  intro t
  refine ⟨?_,fun h => sm t (xs t h)⟩
  intro mt
  apply Classical.byContradiction
  intro nt
  obtain ⟨r,mr,nr,least⟩ := modelOrdered (fun t => ¬ X t) ⟨t,mt,nt⟩
  have low : ∀ a, Model a → a < r → X a := by
    intro a ma lt
    exact Classical.byContradiction fun bad => (by have := least a ma bad; grind only)
  by_cases small : r < 1
  · obtain ⟨j,e⟩ := (first_unit small).mp mr
    exact nr (e.symm ▸ base j)
  obtain ⟨B,h⟩ := Cell.exists_cell (show 1 ≤ r by grind only)
  have br := (B.bounds h).1
  have bs : S B.base := xs _ (low _ B.base_mem (by grind only))
  have gm : HasGap S B.base (bit (B.k+1)) := by
    have := bit_mono (Nat.zero_le B.k)
    rw [bit] at this
    have := bit_twice B.k
    exact ⟨bs,bit_pos _,xs _ (low _ B.g.1.1 (by grind only)),
      fun y hy => B.g.1.le (sm _ hy)⟩
  let j := B.d-(B.k+1)
  have ew : bit (B.k+1) / (2:Rat)^j = bit B.d := by
    rw [width,show B.k+(j+1) = B.d by unfold j; have := B.kd; omega]
  have st : Steps S B.base (j+1) B.fixed := by
    have e : B.fixed = chain B.base B.k (j+1) := by
      unfold Cell.fixed
      rw [chain_formula,ew]
      have := bit_twice B.k
      grind only
    rw [e]
    have u := bit_mono (Nat.zero_le B.k)
    rw [bit] at u
    have below : ∀ n, S (chain B.base B.k n) := fun n =>
      xs _ (low _ (B.g.chain_succ n).2.1 (by have := bit_pos (B.k+n); unfold chain; grind only))
    suffices ∀ n, Steps S B.base n (chain B.base B.k n) from this _
    intro n
    induction n with
    | zero => exact ⟨bs,chain_zero⟩
    | succ i ih =>
      have s := B.g.chain_succ i
      exact ⟨_,ih,below _,below _,s.2.2.1,fun c sc => s.2.2.2 _ (sm _ sc)⟩
  have range := B.range h
  unfold Cell.cap at range
  have strict := B.strict h
  have xa := low _ B.fixed_mem (by grind only)
  have xz := low _ ((B.affine h).mp mr) (by grind only)
  apply nr
  apply build _ _ _ xa xz
  refine ⟨_,_,gm,j,?_⟩
  dsimp only
  rw [ew]
  unfold Cell.Contains Cell.left Cell.edge Cell.top at h
  have := bit_twice B.d
  refine ⟨by grind only,by grind,st,range.1,range.2,?_,by unfold Cell.child; grind⟩
  rw [Rat.abs_of_nonpos (by grind only)]
  grind only

end Pilot

-- 模块 Pilot.TreeSpec



namespace ENX

inductive Tree where
  | leaf
  | join (l r : Tree)

def value : Tree → Rat
  | .leaf => 0
  | .join l r => (value l + value r + 1) / 2

def legal : Tree → Prop
  | .leaf => True
  | .join l r => legal l ∧ legal r ∧ (value l - value r).abs < 1

def F (x : Rat) : Prop := ∃ t, legal t ∧ value t = x
abbrev Point := {x : Rat // F x}

def Next (x y : Point) : Prop :=
  x.val < y.val ∧ ∀ z : Point, x.val < z.val → y.val ≤ z.val


noncomputable def s (x : Point) : Point := by
  classical
  exact if h : ∃ y, Next x y then Classical.choose h else x

noncomputable def iter (x : Point) : Nat → Point
  | 0 => x
  | n+1 => s (iter x n)

noncomputable def width (x : Point) (n : Nat) : Rat :=
  2 * ((s x).val - x.val) / (2 : Rat)^n

noncomputable def ell (x : Point) (n : Nat) : Rat :=
  (s x).val + 1 - width x n

def Statement : Prop :=
  (∀ x : Point, Next x (s x)) ∧
  ∀ (x : Point) (n : Nat), 1 ≤ n → ∀ r : Point,
    ell x n ≤ r.val → r.val < ell x (n+1) →
    ∃ z : Point, x.val+1-width x n ≤ z.val ∧ z.val < x.val+1 ∧
      ((iter x n).val - z.val).abs < 1 ∧
      r.val = ((iter x n).val + z.val + 1)/2

end ENX

-- 模块 Pilot.TreeBridge



namespace ENX
open Pilot

theorem strict_distance (x y : Rat) :
    (x-y).abs < 1 ↔ x < y+1 ∧ y < x+1 := by
  by_cases h : 0 ≤ x-y
  · rw [Rat.abs_of_nonneg h]; grind only
  · rw [Rat.abs_of_nonpos (show x-y ≤ 0 by grind only)]; grind only

theorem tree_iff (x : Rat) : F x ↔ Fusible x := by
  constructor
  · rintro ⟨t,h,rfl⟩
    induction t with
    | leaf => exact .zero
    | join l r il ir =>
      rw [legal,strict_distance] at h
      exact .fuse _ _ (il h.1) (ir h.2.1) h.2.2.1 h.2.2.2
  · intro fx
    induction fx with
    | zero => exact ⟨.leaf, trivial, rfl⟩
    | fuse a b _ _ ab ba ia ib =>
      obtain ⟨l,hl,rfl⟩ := ia
      obtain ⟨r,hr,rfl⟩ := ib
      exact ⟨.join l r,⟨hl,hr,(strict_distance _ _).mpr ⟨ab,ba⟩⟩,rfl⟩

theorem ordinary (x : Point) : Fusible x.val := (tree_iff _).mp x.property

theorem next_spec (x : Point) : Next x (s x) := by
  have fx := ordinary x
  have large := Fusible.fuse _ _ fx fx (by grind only) (by grind only)
  obtain ⟨y,fy,xy,best⟩ :=
    fusibleOrdered (fun t => x.val < t) ⟨_,large,by grind⟩
  have ex : ∃ y, Next x y :=
    ⟨⟨y,(tree_iff _).mpr fy⟩,xy,fun z => best _ (ordinary z)⟩
  unfold s
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

theorem steps_iter (x : Point) (n : Nat) : Steps Fusible x.val n (iter x n).val := by
  induction n with
  | zero => exact ⟨ordinary x,rfl⟩
  | succ n ih =>
    rw [Steps,iter]
    have h := next_spec (iter x n)
    refine ⟨_,ih,ordinary _,ordinary _,h.1,?_⟩
    intro t ft lt
    by_cases e : (iter x n).val < t
    · have ne : (s (iter x n)).val ≤ t := h.2 ⟨t,(tree_iff _).mpr ft⟩ e
      grind only
    · grind only

theorem gap (x : Point) : HasGap Fusible x.val ((s x).val-x.val) := by
  have h := next_spec x
  have := h.1
  unfold HasGap
  rw [show x.val+((s x).val-x.val)=(s x).val by grind only]
  exact ⟨ordinary x,by grind only,ordinary _,fun y fy => h.2 ⟨y,(tree_iff _).mpr fy⟩⟩

theorem width_succ (x : Point) (j : Nat) :
    width x (j+1) = ((s x).val-x.val)/(2:Rat)^j := by
  unfold width
  rw [Rat.pow_succ]
  grind

theorem endpoints (x : Point) (j : Nat) :
    let m := (s x).val-x.val
    let w := m/(2:Rat)^j
    width x (j+1) = w ∧ ell x (j+1) = x.val+1+m-w ∧
      ell x (j+1+1) = x.val+1+m-w/2 := by
  dsimp only [ell]
  rw [width_succ,width_succ,Rat.pow_succ]
  grind

theorem statement_iff : Statement ↔ Pilot.Conjecture71 := by
  constructor
  · intro H x m gm j r fr w lo hi
    let X : Point := ⟨x,(tree_iff _).mpr gm.1⟩
    have h := next_spec X
    have xy : x < (s X).val := h.1
    have le := gm.2.2.2 _ (ordinary (s X)) xy
    have ge : (s X).val ≤ x+m :=
      h.2 ⟨x+m,(tree_iff _).mpr gm.2.2.1⟩ (by change x < x+m; have := gm.2.1; grind only)
    have me : (s X).val-X.val = m := by change (s X).val-x=m; grind only
    obtain ⟨we,el,er⟩ := endpoints X j
    rw [me] at we el er
    obtain ⟨z,zl,zh,leg,eq⟩ := H.2 X (j+1) (by omega) ⟨r,(tree_iff _).mpr fr⟩
      (by rw [el]; exact lo) (by rw [er]; exact hi)
    rw [we] at zl
    obtain ⟨az,za⟩ := (strict_distance _ _).mp leg
    change r = _ at eq
    exact ⟨_,z.val,steps_iter X (j+1),⟨ordinary _,ordinary z,az,za,by grind⟩,zl,zh⟩
  · intro H
    refine ⟨next_spec,?_⟩
    rintro x (_|j) hn r lo hi
    · omega
    obtain ⟨we,el,er⟩ := endpoints x j
    rw [el] at lo
    rw [er] at hi
    obtain ⟨a,z,st,⟨_,fz,az,za,eq⟩,zl,zh⟩ := H _ _ (gap x) j _ (ordinary r) lo hi
    have ea := st.unique (steps_iter x (j+1))
    rw [we,← ea]
    exact ⟨⟨z,(tree_iff _).mpr fz⟩,zl,zh,(strict_distance _ _).mpr ⟨az,za⟩,by
      change r.val = (a+z+1)/2; grind⟩

end ENX

-- 模块 Pilot.Structure





namespace Pilot.Digit
open Pilot.Exchange

variable {x t g : Rat} {d : Nat}



theorem isolated_mesh (i : Isolated Model x) (pos : 0 < x) :
    0 < exponent x ∧ (∀ j, OnMesh x j ↔ exponent x ≤ j) ∧
    Pred Model x (x-bit (exponent x)) ∧
    Succ x (x+bit (exponent x+1)) := by
  obtain ⟨n,u,k,v,a,e⟩ := isolatedWord i.1 pos i.2
  have p := (modelPrecision.step i pos).2.2
  have q : Pred Model x (x-bit (k+1)) := by
    have iso := i.2
    rw [e] at iso ⊢
    exact isolatedPredecessor v a iso
  have eq := pred_unique p q
  have ex : exponent x = k+1 := bit_inj (by grind only)
  refine ⟨by omega,?_,p,(gap_exp i.1).1⟩
  intro j
  rw [ex,e]
  exact mesh_iff v




theorem round_near (mt : Model t) (mg : OnMesh g d) (ng : 0 ≤ g)
    (lo : g-bit d < t) (hi : t < g+bit d) : Model g := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨a,ma,ag,best⟩ := modelFloor ng
  obtain ⟨k,h⟩ := gap_exists ma
  have lt : a < g := by
    have ne : a ≠ g := fun e => miss (e ▸ ma)
    grind only
  have gt : g < a+bit (k+1) := by
    by_cases le : a+bit (k+1) ≤ g
    · have := best _ h.1.1 le
      have := bit_pos (k+1)
      grind only
    · grind only
  have kd : k+1 < d := by
    by_cases le : d ≤ k+1
    · have := ((mg.finer le).sub (h.2.finer (Nat.le_succ _))).minimal
        (by grind only)
      grind only
    · omega
  have am := h.2.finer (show k ≤ d by omega)
  have bm := am.add ((OnMesh.bit_self (k+1)).finer (by omega))
  have := (mg.sub am).minimal (by grind only)
  have := (bm.sub mg).minimal (by grind only)
  have := h.1.le mt (by grind only)
  grind only


theorem round_up_limit (mt : Model t) (mg : OnMesh g d)
    (lo : g-bit d < t) (lt : t < g) : Limit Model g := by
  have := nonneg mt
  have := bit_pos d
  have m := round_near mt mg (by grind only) lo (by grind only)
  apply Classical.byContradiction
  intro iso
  obtain ⟨_,mesh,p,_⟩ := isolated_mesh ⟨m,iso⟩ (by grind only)
  have := bit_mono ((mesh d).mp mg)
  have := p.2.2 _ mt lt
  grind only


theorem limit_sub_bit (lim : Limit Model x) (ax : OnMesh x d) :
    Model (x-bit d) := by
  have pos : 0 < x := by have := limit_ge_one lim; grind only
  have := ax.minimal pos
  have := bit_pos d
  obtain ⟨t,mt,lo,hi⟩ := lim (x-bit d) (by grind only)
  exact round_near mt (ax.sub (OnMesh.bit_self d))
    (by grind only) (by grind only) (by grind only)



theorem mesh_rounding (mt : Model t) (d : Nat) :
    ∃ a b, OnMesh a d ∧ OnMesh b d ∧ Model a ∧ Model b ∧
      a ≤ t ∧ t < a+bit d ∧ b-bit d < t ∧ t ≤ b ∧
      (t < b → Limit Model b) := by
  let z := (t / bit d).floor
  let a := (z:Rat)*bit d
  have am : OnMesh a d := ⟨z,rfl⟩
  have pos := bit_pos d
  have le : a ≤ t := by
    have h := Rat.floor_le (t / bit d)
    apply Classical.byContradiction
    intro n
    have l : t / bit d < (z:Rat) := (Rat.div_lt_iff pos).mpr (Rat.not_le.mp n)
    exact Rat.not_le.mpr l h
  have hi : t < a+bit d := by
    have l := (Rat.div_lt_iff pos).mp (Rat.lt_floor_add_one (t / bit d))
    rw [Rat.intCast_add,Rat.intCast_one,Rat.add_mul,Rat.one_mul] at l
    exact l
  have na : 0 ≤ a := by
    have := nonneg mt
    by_cases h : a < 0
    · have ax : OnMesh 0 d := OnMesh.integer 0 d
      have := (ax.sub am).minimal (by grind only)
      grind only
    · grind only
  have ma := round_near mt am na (by grind only) hi
  by_cases eq : a = t
  · exact ⟨a,a,am,am,ma,ma,le,hi,by grind only,by grind only,by grind only⟩
  have bm := am.add (OnMesh.bit_self d)
  have low : a+bit d-bit d < t := by grind only
  have lim := round_up_limit mt bm low hi
  exact ⟨a,a+bit d,am,bm,ma,modelClosed lim,le,hi,low,by grind only,fun _ => lim⟩



structure ModelStructure : Prop where
  ordered : OrderedSet Model
  closed : ∀ {x}, Limit Model x → Model x
  unit : ∀ {x : Rat}, x < 1 → (Model x ↔ ∃ j, x = 1-bit j)
  integers : ∀ n : Nat, Limit Model ((n:Rat)+1)
  isolated : ∀ {x}, Isolated Model x → 0 < x →
    0 < exponent x ∧ (∀ j, OnMesh x j ↔ exponent x ≤ j) ∧
    Pred Model x (x-bit (exponent x)) ∧ Succ x (x+bit (exponent x+1))
  subtract : ∀ {x d}, Limit Model x → OnMesh x d → Model (x-bit d)
  wallTest : ∀ {x D}, Model x → Dyadic D → 0 ≤ D →
    (∃ e, OnMesh x e ∧ D ≤ bit e) → (Model (x+1-D) ↔ AcceptValue x D)
  wall : ∀ {x}, Model x → Model (x+1) ∧ Limit Model (x+1)

theorem model_structure : ModelStructure where
  ordered := modelOrdered
  closed := modelClosed
  unit := first_unit
  integers := integer_limit
  isolated := isolated_mesh
  subtract := limit_sub_bit
  wallTest := arbitrary_test
  wall := fun mx => ⟨model_add_one mx,wall_limit mx⟩

end Pilot.Digit

-- 模块 Pilot.Nesting



namespace Pilot.Digit




def Dom (p q : Nat) : List Nat → List Nat → Prop
  | _, [] => True
  | [], _::_ => False
  | i::is, j::js => i+q ≤ j+p ∧ Dom p q is js

theorem dom_shift {p q r s : Nat} {E D : List Nat}
    (h : Dom p q E D) (adv : s+p ≤ q+r) : Dom r s E D := by
  induction D generalizing E with
  | nil => cases E <;> exact True.intro
  | cons j js ih =>
    cases E with
    | nil => exact False.elim h
    | cons i is => exact ⟨by have := h.1; omega,ih h.2⟩



theorem dom_tail {p q j : Nat} {E js : List Nat}
    (h : Dom p q E (j::js)) (v : Valid (j+1) js) :
    Dom p (q+1) E js := by
  induction js generalizing E j with
  | nil => cases E <;> exact True.intro
  | cons k ks ih =>
    cases E with
    | nil => exact False.elim h
    | cons i is =>
      rw [Dom] at h
      rw [Valid] at v
      exact ⟨by omega,ih h.2 v.2⟩

theorem nestedRun {x y : Rat} {k l p q : Nat} {E D : List Nat}
    (mx : Model x) (my : Model y) (xy : x ≤ y)
    (pk : p ≤ k) (ql : q ≤ l)
    (ax : OnMesh x (k-p)) (ay : OnMesh y (l-q))
    (ve : Valid (k+1) E) (vd : Valid (l+1) D)
    (dom : Dom p q E D) (src : Run Model x p E) : Run Model y q D := by
  induction D generalizing E x y k l p q with
  | nil => exact True.intro
  | cons j js ih =>
    by_cases empty : js = []
    · exact Or.inl empty
    cases E with
    | nil => exact False.elim dom
    | cons i is =>
      have ne : is ≠ [] := by
        intro h
        subst is
        cases js with
        | nil => exact empty rfl
        | cons => exact dom.2
      have xp : 0 < x := by
        rw [Run] at src
        exact (src.resolve_left ne).1
      have yp : 0 < y := by grind only
      rw [Valid] at ve vd
      obtain ⟨a,r,ma,lt,rle,al,stepA,readA⟩ := safeStep mx xp pk (d := i) ve.1 ax
      obtain ⟨b,s,mb,lt',sle,bl,stepB,readB⟩ := safeStep my yp ql (d := j) vd.1 ay
      apply (readB js).mpr
      have tail := (readA is).mp src
      have both : a ≤ b → s+p ≤ q+r → Run Model b s js :=
        fun ab adv => ih ma mb ab rle sle al bl ve.2 vd.2 (dom_shift dom.2 adv) tail
      have first := dom.1
      have wt : i-p ≤ j-q := by omega
      rcases stepA with ⟨lx,ea,er⟩ | ⟨pa,er⟩ <;>
        rcases stepB with ⟨ly,eb,es⟩ | ⟨pb,es⟩
      · have := bit_mono wt
        exact both (by grind only) (by omega)
      · have strict : x < y := by
          by_cases eq : x = y
          · subst y; exact False.elim (pred_not_limit pb lx)
          · grind only
        subst s
        exact ih (E := i::is) mx mb (pb.2.2 x mx strict) pk sle ax bl ve vd.2 (dom_tail dom vd.2) src
      · have strict : x < y := by
          by_cases eq : x = y
          · subst y; exact False.elim (pred_not_limit pa ly)
          · grind only
        have mesh := (ay.finer (show l-q ≤ j-q by omega)).sub
          (ax.finer (show k-p ≤ j-q by omega))
        have := mesh.minimal (by grind only)
        exact both (by grind only) (by omega)
      · exact both (pb.2.2 a ma (by grind only)) (by omega)


private theorem fine_head {k i : Nat} {is : List Nat} (valid : Valid 0 (i::is))
    (h : value (i::is) ≤ bit k) (ne : is ≠ []) : Valid (k+1) (i::is) := by
  refine ⟨?_,valid.2⟩
  cases is with
  | nil => contradiction
  | cons a as =>
    have := value_nonneg as
    have := bit_pos a
    rw [value,value] at h
    by_cases lt : k < i
    · exact lt
    · have := bit_mono (show i ≤ k by omega)
      grind only


theorem nested {x y : Rat} {k l : Nat} {E D : List Nat}
    (mx : Model x) (my : Model y) (xy : x ≤ y)
    (ax : OnMesh x k) (ay : OnMesh y l)
    (ve : Valid 0 E) (vd : Valid 0 D)
    (be : value E ≤ bit k) (bd : value D ≤ bit l)
    (dom : Dom 0 0 E D) (src : Accept Model x E) : Accept Model y D := by
  cases D with
  | nil => exact True.intro
  | cons j js =>
    by_cases empty : js = []
    · exact Or.inl empty
    cases E with
    | nil => exact False.elim dom
    | cons i is =>
      have ne : is ≠ [] := by
        intro h
        subst is
        cases js with
        | nil => exact empty rfl
        | cons => exact dom.2
      exact nestedRun (p := 0) (q := 0) (k := k) (l := l) mx my xy
        (Nat.zero_le _) (Nat.zero_le _) ax ay (fine_head ve be ne)
        (fine_head vd bd empty) dom src

end Pilot.Digit

-- 模块 Pilot.Cutoff



namespace Pilot.Digit
open Pilot.Exchange

theorem dom_half (v : List Nat) : Dom 0 0 v (v.map Nat.succ) := by
  induction v with
  | nil => exact True.intro
  | cons i is ih => exact ⟨by omega,ih⟩

theorem halve_deficit {x f : Rat} {k : Nat} (mx : Model x)
    (ax : OnMesh x k) (pos : 0 ≤ f) (le : f ≤ bit k)
    (m : Model (x+1-f)) : Model (x+1-f/2) := by
  have df := (model_dyadic (model_add_one mx)).sub (model_dyadic m)
  rw [show x+1-(x+1-f)=f by grind only] at df
  obtain ⟨v,hv,eq,src⟩ := (arbitrary_test mx df pos ⟨k,ax,le⟩).mp m
  have hw : Valid 0 (v.map Nat.succ) := by
    have h := valid_half hv
    revert h
    cases v.map Nat.succ with
    | nil => exact fun _ => True.intro
    | cons i is => exact fun hv => ⟨Nat.zero_le _,hv.2⟩
  have h := value_half v
  have ew : value (v.map Nat.succ) = f/2 := by grind
  have b : value (v.map Nat.succ) ≤ bit k := by grind only
  have dst := nested mx mx Rat.le_refl ax ax hv hw (by grind only) b (dom_half v) src
  have out := (model_test mx ax hw b).mpr dst
  rwa [ew] at out

theorem exclude_first {r u v : Rat} (B : Cell) (hr : B.Contains r)
    (pair : Split Model r u v) (first : u = B.base + bit (B.k+1)) : Model r := by
  have eq := pair.2.2.2.2
  have mv := pair.2.1
  have kd := B.kd
  apply (B.affine hr).mpr
  by_cases same : B.d = B.k+1
  · have := bit_twice B.k
    rw [show B.child r = v by unfold Cell.child Cell.fixed; rw [same]; grind only]
    exact mv
  have ge : B.k+1 ≤ B.d-1 := by omega
  have twice : bit B.d + bit B.d = bit (B.d-1) := by
    simpa only [show B.d-1+1 = B.d by omega] using bit_twice (B.d-1)
  let f := B.cap - B.child r
  have range := B.range hr
  have pos : 0 < f := by unfold f; grind only
  have bound : 2*f ≤ bit (B.d-1) := by unfold f; grind only
  have ax := B.g.2.finer (show B.k ≤ B.d-1 by omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have test := block_test B.g.1 ax (ay.finer ge) (by grind only) bound
  have ev : B.base+bit (B.k+1)+1-(bit (B.d-1)+2*f)/2 = v := by
    have := bit_twice B.k
    unfold f Cell.cap Cell.child Cell.fixed
    grind
  rw [ev] at test
  have out := halve_deficit B.base_mem ax (by grind only) bound (test.mp mv)
  rwa [show B.base+1-2*f/2 = B.child r by unfold f Cell.cap; grind] at out

end Pilot.Digit

-- 模块 Pilot.Edges


namespace Pilot.Digit
open Pilot.Exchange



theorem Cell.edge_support (B : Cell) {H : Rat} (lo : 0 ≤ H) (hi : H ≤ bit B.d)
    (supp : Model (B.cap-2*H)) : Model (B.left-H) := by
  by_cases z : H = 0
  · rw [show B.left-H = B.left by grind only]; exact B.left_mem
  have kd := B.kd
  by_cases e : B.d = B.k+1
  · have de := bit_twice B.k
    rw [e] at hi
    have h := halve_deficit B.base_mem B.g.2 (f := 2*H)
      (by grind only) (by grind only) supp
    rw [show B.left-H = B.base+1-2*H/2 by unfold left top; rw [e]; grind]
    exact h
  have ge : B.k+1 ≤ B.d-1 := by omega
  have twice : bit B.d + bit B.d = bit (B.d-1) := by
    simpa only [show B.d-1+1 = B.d by omega] using bit_twice (B.d-1)
  have ax := B.g.2.finer (show B.k ≤ B.d-1 by omega)
  have ay := (B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))
  have test := block_test (f := 2*H) B.g.1 ax (ay.finer ge) (by grind only) (by grind only)
  rw [show B.left-H = B.base+bit (B.k+1)+1-(bit (B.d-1)+2*H)/2 by
    unfold left top; grind]
  exact test.mpr supp

theorem Cell.edge_accept (B : Cell) {H : Rat} (lo : 0 ≤ H) (hi : H ≤ bit B.d)
    (acc : AcceptValue B.base (2*H)) : Model (B.left-H) := by
  obtain ⟨v,hv,eq,src⟩ := acc
  have := bit_mono B.kd
  have := bit_twice B.k
  have h := (model_test B.base_mem B.g.2 hv (by grind only)).mpr src
  apply B.edge_support lo hi
  rwa [eq] at h



theorem Cell.cap_sub_limit (B : Cell) (pos : 0 < B.base) :
    Limit Model (B.cap-bit B.d) := by
  by_cases lim : Limit Model B.base
  · have kd := B.kd
    have m := limit_sub_bit lim (B.g.2.finer (show B.k ≤ B.d by omega))
    rw [show B.cap-bit B.d = B.base-bit B.d+1 by unfold cap; grind only]
    exact wall_limit m
  obtain ⟨y,s⟩ := has_pred ⟨B.base_mem,lim⟩ pos
  obtain ⟨i,g,e⟩ := s.gap
  have eq := B.g.unique (show Gap B.base (i+1) by rw [e]; exact g.halve)
  have kd := B.kd
  let D : Cell := ⟨y,i,B.d,g,by omega⟩
  have h : B.cap-bit B.d = D.left := by
    change B.base+1-bit B.d = y+bit (i+1)+1-bit B.d
    rw [e]
  rw [h]
  exact D.left_limit

end Pilot.Digit

-- 模块 Pilot.Overlay



namespace Pilot.Digit
variable {E F : List Nat} {i j d : Nat} {K x f : Rat}

theorem Valid.zero {k : Nat} (h : Valid k E) : Valid 0 E := by
  cases E with
  | nil => exact True.intro
  | cons a l => exact ⟨Nat.zero_le _,h.2⟩

theorem Dom.self (E : List Nat) : Dom 0 0 E E := by
  induction E with
  | nil => exact True.intro
  | cons a l ih => exact ⟨Nat.le_refl _,ih⟩

theorem Dom.prepend (ve : Valid (i+1) E) (h : Dom 0 0 E F) :
    Dom 0 0 (i::E) F := by
  induction F generalizing E i with
  | nil => exact True.intro
  | cons j js ih =>
    cases E with
    | nil => exact False.elim h
    | cons a l =>
      exact ⟨by have := h.1; have := ve.1; omega, ih ve.2 h.2⟩

theorem coarse_head (ve : Valid (i+1) E) (le : bit d ≤ value (i::E)) :
    i ≤ d := by
  by_cases h : i ≤ d
  · exact h
  have := bit_mono (show d+1 ≤ i by omega)
  have := bit_twice d
  have := first_interval ve
  grind only



theorem strip_head (ve : Valid (i+1) E) (mk : OnMesh K d) (pos : 0 < K)
    (small : value F < bit d) (eq : value (i::E) = K+value F) :
    i ≤ d ∧ OnMesh (K-bit i) d ∧ 0 ≤ K-bit i ∧ value E = K-bit i+value F := by
  have := mk.minimal pos
  have := value_nonneg F
  have id := coarse_head ve (d := d) (by grind only)
  have mi := (OnMesh.bit_self i).finer id
  rw [value] at eq
  have := value_nonneg E
  refine ⟨id,mk.sub mi,?_,by grind only⟩
  by_cases h : 0 < bit i-K
  · have := (mi.sub mk).minimal h
    grind only
  · grind only

theorem drop_coarse (ve : Valid 0 E) (vf : Valid 0 F) (mk : OnMesh K d)
    (pos : 0 ≤ K) (small : value F < bit d) (eq : value E = K+value F) :
    Dom 0 0 E F := by
  induction E generalizing K with
  | nil =>
    rw [value] at eq
    have := value_nonneg F
    have e := unique_word ve vf (by rw [value]; grind only)
    rw [e]; exact Dom.self _
  | cons i E ih =>
    by_cases h : 0 < K
    · obtain ⟨_,m,p,e⟩ := strip_head ve.2 mk h small eq
      exact Dom.prepend ve.2 (ih ve.2.zero m p e)
    · have e := unique_word ve vf (by grind only)
      rw [e]; exact Dom.self _

theorem keep_one_coarse (ve : Valid 0 E) (vf : Valid 0 F) (mk : OnMesh K d)
    (pos : 0 < K) (small : value F < bit d) (eq : value E = K+value F) :
    Dom 0 0 E (d::F) := by
  cases E with
  | nil => rw [value] at eq; have := value_nonneg F; grind only
  | cons i E =>
    obtain ⟨id,m,p,e⟩ := strip_head ve.2 mk pos small eq
    exact ⟨by omega,drop_coarse ve.2.zero vf m p small e⟩





theorem carry_dom (ve : Valid 0 E) (vf : Valid 0 F)
    (eq : value F = value E + bit j) (small : value F < bit d) :
    Dom 0 0 (d::E) F := by
  induction F generalizing E d with
  | nil => exact True.intro
  | cons i F ih =>
    have := (first_interval vf.2).1
    have di : d < i := by
      by_cases h : i ≤ d
      · have := bit_mono h; grind only
      · omega
    refine ⟨by omega,?_⟩
    have rest := value_lt vf.2
    have := value_nonneg E
    have := bit_pos j
    have ij := coarse_head vf.2 (d := j) (by grind only)
    rw [value] at eq
    by_cases h : value E < bit i
    · have := bit_mono ij
      exact drop_coarse ve vf.2.zero
        (((OnMesh.bit_self i).finer ij).sub (OnMesh.bit_self j))
        (by grind only) (by grind only) (by grind only)
    cases E with
    | nil => rw [value] at h; have := bit_pos i; grind only
    | cons a E =>
      have ai := coarse_head ve.2 (d := i) (by grind only)
      have ia := head_forced ve.2 vf.2 (by rw [show value (i::F) = bit i+value F by rfl]; grind only)
      have : a = i := by omega
      subst a
      rw [value] at eq
      exact ih ve.2.zero vf.2.zero (by grind only) rest

end Pilot.Digit

-- 模块 Pilot.Deficits


namespace Pilot.Digit
variable {x f K : Rat} {k d j : Nat}

theorem deficit_dyadic (mx : Model x) (m : Model (x+1-f)) : Dyadic f := by
  have h := (model_dyadic (model_add_one mx)).sub (model_dyadic m)
  rwa [show x+1-(x+1-f) = f by grind only] at h

theorem below_unit (k : Nat) : bit k ≤ 1 := by
  have h := bit_mono (Nat.zero_le k)
  rwa [bit] at h

theorem finer_word {v : List Nat} (hv : Valid 0 v) (h : value v < bit d) :
    Valid (d+1) v := by
  rcases tail_choices (d := d) (by grind only : value v ≤ bit d) hv with e|e
  · rw [e,value,value] at h; grind only
  · exact e



theorem trim_prefix (mx : Model x) (ax : OnMesh x k)
    (mk : OnMesh K d) (nk : 0 ≤ K) (nf : 0 ≤ f) (sm : f < bit d)
    (le : K+f ≤ bit k) (m : Model (x+1-(K+f))) :
    Model (x+1-f) ∧ (0 < K → Model (x+1-(bit d+f))) := by
  have df := deficit_dyadic mx m
  have sub := df.sub (show Dyadic K from ⟨d,mk⟩)
  rw [show K+f-K = f by grind only] at sub
  obtain ⟨E,ve,ee,src⟩ := (arbitrary_test mx df (by grind only) ⟨k,ax,le⟩).mp m
  have := below_unit k
  obtain ⟨F,vf,ef⟩ := expansion sub nf (by grind only)
  have pull : ∀ D, Valid 0 D → Dom 0 0 E D → value D ≤ bit k →
      Model (x+1-value D) := by
    intro D vd dom bd
    exact (model_test mx ax vd bd).mpr
      (nested mx mx Rat.le_refl ax ax ve vd (by grind only) bd dom src)
  constructor
  · rw [← ef]
    exact pull F vf (drop_coarse ve vf mk nk (by grind only) (by grind only)) (by grind only)
  · intro pos
    have := mk.minimal pos
    have vd : Valid 0 (d::F) := ⟨Nat.zero_le _,finer_word vf (by grind only)⟩
    have dom := keep_one_coarse ve vf mk pos (by grind only) (by grind only)
    have dst := pull _ vd dom (by rw [value]; grind only)
    rwa [value,ef] at dst



theorem repay_bit (mx : Model x) (ax : OnMesh x k) (dj : d ≤ j)
    (nf : 0 ≤ f) (sm : f < bit d) (le : bit d-bit j+f ≤ bit k)
    (m : Model (x+1-(bit d-bit j+f))) : Model (x+1-f) := by
  have bd := bit_mono dj
  by_cases h : f < bit j
  · exact (trim_prefix mx ax (((OnMesh.bit_self d).finer dj).sub (OnMesh.bit_self j))
      (by grind only) nf h le m).1
  have df := deficit_dyadic mx m
  have dg := df.sub (show Dyadic (bit d) from ⟨d,OnMesh.bit_self d⟩)
  rw [show bit d-bit j+f-bit d = f-bit j by grind only] at dg
  have ff := dg.add (show Dyadic (bit j) from ⟨j,OnMesh.bit_self j⟩)
  rw [show f-bit j+bit j=f by grind only] at ff
  have := bit_pos j
  have := below_unit d
  obtain ⟨G,vg,eg⟩ := expansion dg (by grind only) (by grind only)
  obtain ⟨F,vf,ef⟩ := expansion ff nf (by grind only)
  have vs : Valid 0 (d::G) := ⟨Nat.zero_le _,finer_word vg (by grind only)⟩
  have es : value (d::G) = bit d-bit j+f := by rw [value]; grind only
  have dom := carry_dom (j := j) (d := d) vg vf (by grind only) (by grind only)
  have src := (model_test mx ax vs (by grind only)).mp (by rwa [es])
  have dst := nested mx mx Rat.le_refl ax ax vs vf (by grind only) (by grind only) dom src
  rw [← ef]
  exact (model_test mx ax vf (by grind only)).mpr dst

end Pilot.Digit

-- 模块 Pilot.FullCutoff



namespace Pilot.Digit
open Pilot.Exchange
variable {r u v f : Rat} {j : Nat}

theorem double_bit {d : Nat} (p : 0 < d) : 2*bit d = bit (d-1) := by
  have h := bit_twice (d-1)
  rw [show d-1+1=d by omega] at h
  grind only



theorem middle_width (B : Cell) (lo : B.k+1 < j) (hi : j < B.d)
    (pos : 0 < f) (sm : f < bit B.d)
    (mv : Model (B.base+1+bit j-bit B.d-f)) : Model (B.base+1-f) := by
  let K := bit (B.k+1)-2*bit j+2*bit B.d
  have w := double_bit (d := B.d) (by omega)
  have b := double_bit (d := j) (by omega)
  have := bit_mono (show B.k+1 ≤ j-1 by omega)
  have := bit_mono (show B.d-1 ≥ j by omega)
  have := bit_pos B.d
  have nk : 0 ≤ K := by unfold K; grind only
  have mk : OnMesh K (B.d-1) := by
    unfold K
    rw [b,w]
    exact (((OnMesh.bit_self (B.k+1)).finer (by omega)).sub
      ((OnMesh.bit_self (j-1)).finer (by omega))).add (OnMesh.bit_self (B.d-1))
  have bound : K+2*f ≤ bit (B.k+1) := by unfold K; grind only
  have ax := B.g.2.finer (Nat.le_succ _)
  have ay := ax.add (OnMesh.bit_self _)
  have test := block_test (f := K+2*f) B.g.1 ax ay (by grind only) bound
  have out := test.mp (by
    rw [show B.base+bit (B.k+1)+1-(bit (B.k+1)+(K+2*f))/2 =
      B.base+1+bit j-bit B.d-f by unfold K; grind]
    exact mv)
  have mid := (trim_prefix B.base_mem ax mk nk (by grind only) (by grind only) bound out).1
  have last := halve_deficit B.base_mem ax (by grind only) (by grind only) mid
  rwa [show 2*f/2=f by grind] at last

theorem chain_output (B : Cell) (hr : B.Contains r)
    (pair : Split Model r u v) (lo : B.k+1 ≤ j)
    (eq : u = B.base+bit B.k-bit j) : Model r := by
  by_cases left : r = B.left
  · rw [left]; exact B.left_mem
  by_cases first : j = B.k+1
  · have := bit_twice B.k
    exact exclude_first B hr pair (by rw [first] at eq; grind only)
  let f := B.cap - B.child r
  have ran := B.range hr
  have pos : 0 < f := by unfold f; grind only
  have sm : f < bit B.d := by
    have := B.formula r
    have := hr.1
    unfold Cell.left at *
    unfold f
    grind only
  have ev : v = B.base+1+bit j-bit B.d-f := by
    have := pair.2.2.2.2
    unfold f Cell.cap Cell.child Cell.fixed
    grind only
  have m := pair.2.1
  rw [ev] at m
  apply (B.affine hr).mpr
  rw [show B.child r = B.base+1-f by unfold f Cell.cap; grind only]
  by_cases h : j < B.d
  · exact middle_width B (by omega) h pos sm m
  have := bit_twice B.k
  have := bit_mono B.kd
  have := bit_pos j
  apply repay_bit B.base_mem B.g.2 (show B.d ≤ j by omega)
    (by grind only) sm (by grind only)
  rwa [show B.base+1-(bit B.d-bit j+f)=B.base+1+bit j-bit B.d-f by grind only]

theorem cutoff (B : Cell) (hr : B.Contains r) (missing : ¬ Model r)
    (early : Earlier Model r) (pair : Split Model r u v) : B.base+bit B.k < u := by
  have iso := missing_isolated modelClosed missing early pair
  have ne : B.base+bit B.k ≠ u := fun e => iso.2 (e ▸ B.g.nextLimit.2.2.1)
  have lo : B.base < u := by
    have := (B.bounds hr).1
    have := pair.2.2.2.1
    have := pair.2.2.2.2
    grind only
  by_cases cut : B.base+bit B.k < u
  · exact cut
  obtain ⟨i,eq⟩ := B.g.exhaust iso.1 (by grind only) (by grind only)
  cases i with
  | zero => rw [chain_zero] at eq; grind only
  | succ i =>
    exact False.elim (missing (chain_output B hr pair (j := B.k+(i+1)) (by omega) eq))

theorem after_cutoff (H : Minimal Model r u v) (B : Cell) (hr : B.Contains r) :
    B.base + bit B.k < u ∧ 1 < u ∧ v < B.cap ∧
    ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
      (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit D.d ≤ bit (exponent u) := by
  have cut := cutoff B hr H.missing H.earlier H.pair
  have := limit_ge_one B.g.nextLimit.2.2.1
  obtain ⟨D,hv,du,paths,ineq⟩ := concreteExchange H B hr cut
  have vc : v < B.cap := by
    have h := (B.bounds hr).2
    unfold Cell.top at h
    have := H.pair.2.2.2.2
    have := bit_twice B.k
    unfold Cell.cap
    grind only
  have ed : exponent u ≤ D.d := by
    by_cases e : exponent u ≤ D.d
    · exact e
    have := bit_mono (show D.d+1 ≤ exponent u by omega)
    grind only
  exact ⟨cut,by grind only,vc,D,hv,du,paths,bit_mono ed⟩

end Pilot.Digit

-- 模块 Pilot.LeftCell




namespace Pilot.Digit
open Pilot.Exchange
variable {t x : Rat} {d : Nat}

theorem OnMesh.twice (h : OnMesh x (d+1)) : OnMesh (2*x) d := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [hz,← bit_twice d,Rat.mul_add]; grind only⟩

theorem OnMesh.half (h : OnMesh x d) : OnMesh (x/2) (d+1) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,by rw [hz,← bit_twice d,Rat.mul_add]; grind⟩

theorem OnMesh.one (d : Nat) : OnMesh 1 d := OnMesh.integer 1 d

namespace Cell
variable (B : Cell)

def EndsAt (t : Rat) : Prop := B.left < t ∧ t ≤ B.edge

theorem left_mesh : OnMesh B.left B.d :=
  (((B.g.2.finer (Nat.le_succ _)).add (OnMesh.bit_self (B.k+1))).finer B.kd
    |>.add (OnMesh.one _)).sub (OnMesh.bit_self _)

theorem cap_mesh : OnMesh B.cap B.d :=
  (B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)).add (OnMesh.one _)

theorem fixed_mesh : OnMesh B.fixed B.d :=
  (((B.g.2.add (OnMesh.bit_self _)).finer (show B.k ≤ B.d by have := B.kd; omega))).sub
    (OnMesh.bit_self _)

theorem child_mesh (le : B.d ≤ d) (mt : OnMesh t (d+1)) : OnMesh (B.child t) d :=
  (mt.twice.sub (OnMesh.one _)).sub (B.fixed_mesh.finer le)

theorem mesh_back (le : B.d ≤ d) (mt : OnMesh (B.child t) d) : OnMesh t (d+1) := by
  have h := ((mt.add (B.fixed_mesh.finer le)).add (OnMesh.one _)).half
  rwa [show (B.child t+B.fixed+1)/2 = t by unfold child; grind] at h

theorem edge_lim : Limit Model B.edge := by
  let D : Cell := ⟨B.base,B.k,B.d+1,B.g,by have := B.kd; omega⟩
  exact D.left_limit

theorem child_edge : B.child B.edge = B.cap := by
  have h := B.formula B.edge
  have := bit_twice B.d
  unfold edge at *
  grind only

theorem closed_affine (lo : B.left ≤ t) (hi : t ≤ B.edge) :
    Model t ↔ Model (B.child t) := by
  by_cases h : t = B.edge
  · rw [h,B.child_edge]
    exact iff_of_true (modelClosed B.edge_lim) (model_add_one B.base_mem)
  exact B.affine ⟨lo,by grind only⟩

theorem end_exists (lim : Limit Model t) (nw : ¬ Wall t) : ∃ B : Cell, B.EndsAt t := by
  obtain ⟨C,h⟩ := exists_cell (limit_ge_one lim)
  by_cases e : C.left = t
  · have ge : C.k+1 ≤ C.d-1 := by
      have := C.kd
      by_cases eq : C.d = C.k+1
      · apply False.elim
        apply nw
        unfold Wall
        rw [← e,show C.left-1 = C.base by unfold left top; rw [eq]; grind only]
        exact C.base_mem
      omega
    let D : Cell := ⟨C.base,C.k,C.d-1,C.g,ge⟩
    refine ⟨D,?_⟩
    change C.top-bit (C.d-1) < t ∧ t ≤ C.top-bit (C.d-1+1)
    have := bit_lt (show C.d-1 < C.d by omega)
    rw [show C.d-1+1=C.d by omega,← e]
    unfold left
    grind only
  exact ⟨C,by unfold Contains at h; unfold EndsAt; grind only⟩

theorem end_bounds (h : B.EndsAt t) : B.cap < t ∧ B.child t ≤ B.cap ∧
    B.cap - bit B.d < B.child t := by
  have hf := B.formula t
  have := bit_mono B.kd
  have := bit_twice B.d
  unfold EndsAt left edge top at h
  unfold top cap at hf
  unfold cap
  grind only

theorem limit_child (h : B.EndsAt t) : Limit Model t ↔ Limit Model (B.child t) := by
  obtain ⟨lo,hi⟩ := h
  constructor
  · intro lim z zt
    obtain ⟨s,ms,a,b⟩ := lim (max B.left ((z+1+B.fixed)/2)) (by
      unfold child at zt; grind)
    have hs : B.Contains s := by unfold Contains; grind
    exact ⟨B.child s,(B.affine hs).mp ms,by unfold child; grind,by unfold child; grind only⟩
  · intro lim z zt
    obtain ⟨s,ms,a,b⟩ := lim (B.child (max B.left z)) (by unfold child; grind)
    let y := (s+1+B.fixed)/2
    have e : B.child y = s := by unfold child y; grind
    have yb : max B.left z < y ∧ y < t := by unfold child at a b e; grind
    have hs : B.Contains y := by unfold Contains; grind
    exact ⟨y,(B.affine hs).mpr (e.symm ▸ ms),by grind,yb.2⟩

theorem end_index (h : B.EndsAt t) (mt : OnMesh t d) : B.d+1 ≤ d := by
  have len : B.edge-B.left = bit (B.d+1) := by
    have := bit_twice B.d
    unfold edge left
    grind only
  by_cases e : B.d+1 ≤ d
  · exact e
  have := ((mt.finer (show d ≤ B.d by omega)).sub B.left_mesh).minimal
    (by have := h.1; grind only)
  have := h.2
  have := bit_lt (Nat.lt_succ_self B.d)
  grind only

end Cell
end Pilot.Digit

-- 模块 Pilot.Support



namespace Pilot.Digit
open Pilot.Exchange
variable {t x G : Rat} {d k : Nat}

structure SupportData (B : Cell) (t G : Rat) (d : Nat) : Prop where
  width : B.d+1 ≤ d
  left : OnMesh B.left (d-1)
  image : OnMesh (B.child t) (d-1)
  lim : Limit Model (B.child t)
  inside : B.left < t-G ∧ t-G < B.edge
  supported : Model (B.child t-2*G)
  base : Model (B.cap-2*G)
  extra : t < B.edge → B.d+2 ≤ d ∧ Model (B.cap-(2*bit d+2*G))

theorem Cell.support (B : Cell) (h : B.EndsAt t) (mt : OnMesh t d)
    (pos : 0 < G) (sm : G < bit d) (m : Model (t-G)) : SupportData B t G d := by
  have lim := round_up_limit m mt (by grind only) (by grind only)
  have wd := B.end_index h mt
  have le : B.d ≤ d-1 := by omega
  have left := B.left_mesh.finer le
  have image := B.child_mesh le (show OnMesh t (d-1+1) by rwa [show d-1+1=d by omega])
  have gap := (mt.sub (B.left_mesh.finer (by omega))).minimal (by have := h.1; grind only)
  have ins : B.left < t-G ∧ t-G < B.edge := by have := h.2; grind only
  have supp : Model (B.child t-2*G) := by
    rw [show B.child t-2*G = B.child (t-G) by unfold child; grind only]
    exact (B.affine (t := t-G) ⟨by have := ins.1; grind only,ins.2⟩).mp m
  let K := B.cap-B.child t
  have mk : OnMesh K (d-1) := (B.cap_mesh.finer le).sub image
  have nk : 0 ≤ K := by unfold K; have := B.end_bounds h; grind only
  have hs := B.range (t := t-G) ⟨by have := ins.1; grind only,ins.2⟩
  have bound : K+2*G ≤ bit B.d := by unfold K child; unfold child at hs; grind only
  have dbl := double_bit (d := d) (by omega)
  have pr := trim_prefix B.base_mem
    (B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)) mk nk
    (by grind only : 0 ≤ 2*G) (by grind only) bound
    (by rw [show B.base+1-(K+2*G) = B.child t-2*G by unfold K cap; grind only]; exact supp)
  refine ⟨wd,left,image,(B.limit_child h).mp lim,ins,supp,pr.1,?_⟩
  intro lt
  have pk : 0 < K := by
    have := B.child_edge
    unfold K child
    unfold child at this
    grind only
  have ge := mk.minimal pk
  have more : B.d+2 ≤ d := by
    by_cases e : d = B.d+1
    · rw [show d-1=B.d by omega] at ge
      grind only
    omega
  rw [dbl]
  exact ⟨more,pr.2 pk⟩

theorem move_deficit {a : Rat} {j : Nat} (ma : Model a) (mx : Model x)
    (le : a ≤ x) (aa : OnMesh a j) (ax : OnMesh x k)
    (lo : 0 ≤ G) (ba : G ≤ bit j) (bx : G ≤ bit k)
    (m : Model (a+1-G)) : Model (x+1-G) := by
  obtain ⟨v,hv,eq,src⟩ :=
    (arbitrary_test ma (deficit_dyadic ma m) lo ⟨j,aa,ba⟩).mp m
  rw [← eq]
  exact (model_test mx ax hv (by grind only)).mpr
    (nested ma mx le aa ax hv hv (by grind only) (by grind only) (Dom.self v) src)



theorem rounded_transfer (mx : Model x) (ax : OnMesh x d)
    (mt : OnMesh t d) (le : t ≤ x+1) (lo : 0 ≤ G)
    (sm : G < bit d) (m : Model (t-G)) : Model (x+1-G) := by
  by_cases zero : G = 0
  · rw [show x+1-G=x+1 by grind only]; exact model_add_one mx
  have pos : 0 < G := by grind only
  have lim := round_up_limit m mt (by grind only) (by grind only)
  by_cases wall : Wall t
  · exact move_deficit (show Model (t-1) from wall) mx (by grind only)
      (mt.sub (OnMesh.one _)) ax lo (by grind only) (by grind only)
      (by rw [show t-1+1-G=t-G by grind only]; exact m)
  obtain ⟨B,h⟩ := Cell.end_exists lim wall
  have data := B.support h mt pos sm m
  have wd := data.width
  have kd := B.kd
  have bd := bit_mono (show B.d+1 ≤ d from wd)
  have := bit_twice B.d
  have a := B.g.2.finer (show B.k ≤ B.d by omega)
  have s := halve_deficit B.base_mem a (f := 2*G) (by grind only) (by grind only) data.base
  rw [show 2*G/2=G by grind] at s
  have lt := (B.end_bounds h).1
  unfold Cell.cap at lt
  exact move_deficit B.base_mem mx (by grind only) a ax lo (by grind only) (by grind only) s

end Pilot.Digit

-- 模块 Pilot.Projection




namespace Pilot.Digit
open Pilot.Exchange

variable {Q y u v r c : Rat} {B D : Cell} {d : Nat}

def Cell.deficit (B : Cell) (r : Rat) := B.cap - B.child r

theorem Cell.base_mesh (B : Cell) : OnMesh B.base B.d :=
  B.g.2.finer (show B.k ≤ B.d by have := B.kd; omega)

theorem Cell.missing_deficit (B : Cell) (h : B.Contains r) (miss : ¬ Model r) :
    0 < B.deficit r ∧ B.deficit r < bit B.d ∧ ¬ Model (B.cap-B.deficit r) := by
  have a : B.left ≠ r := fun e => miss (e ▸ B.left_mem)
  have b := h.1
  unfold left at a b
  have := B.formula r
  have := B.range h
  unfold deficit
  refine ⟨by grind only,by grind only,?_⟩
  rw [show B.cap-(B.cap-B.child r)=B.child r by grind only]
  exact fun m => miss ((B.affine h).mpr m)

theorem Cell.split_sum (B : Cell) (pair : Split Model r u v) :
    u+v = 2*B.base+1+bit B.k-bit B.d-B.deficit r := by
  have := pair.2.2.2.2
  unfold deficit cap child fixed
  grind only

theorem Cell.upper_round (B : Cell) (mt : Model u) (lt : u < B.cap) :
    ∃ q, OnMesh q B.d ∧ q ≤ B.cap ∧ 0 ≤ q-u ∧ q-u < bit B.d ∧
      Model (B.cap-(q-u)) := by
  obtain ⟨_,q,_,mq,_,_,_,_,lo,hi,_⟩ := mesh_rounding mt B.d
  have le : q ≤ B.cap := by
    by_cases h : 0 < q-B.cap
    · have := (mq.sub B.cap_mesh).minimal h
      grind only
    · grind only
  exact ⟨q,mq,le,by grind only,by grind only,
    rounded_transfer B.base_mem B.base_mesh mq le (by grind only) (by grind only)
      (by rw [show q-(q-u)=u by grind only]; exact mt)⟩

theorem one_carry (m : OnMesh c d) (lo : -bit d < c) (hi : c < 2*bit d) :
    c = 0 ∨ c = bit d := by
  have z : OnMesh 0 d := OnMesh.integer 0 d
  by_cases h : c < 0
  · have := (z.sub m).minimal (by grind only); grind only
  by_cases p : 0 < c
  · have := m.minimal p
    by_cases w : bit d < c
    · have := (m.sub (OnMesh.bit_self d)).minimal (by grind only); grind only
    · exact .inr (by grind only)
  · exact .inl (by grind only)

structure Projection (B D : Cell) (r u v Q y c : Rat) : Prop where
  pair : Minimal Model r u v
  outBlock : B.Contains r
  inBlock : D.Contains v
  paths : ∀ n, path A (n+1) u ≤ path A n D.fixed
  mq : OnMesh Q B.d
  my : OnMesh y B.d
  lq : Limit Model Q
  sy : Model y
  yx : y ≤ B.base
  qlo : B.base+bit B.k+bit B.d ≤ Q
  qhi : Q ≤ B.cap
  sep : 0 < Q-y ∧ Q-y ≤ 1
  first : 0 < Q-u ∧ Q-u < bit B.d
  second : 0 < y+1-v ∧ y+1-v < bit B.d
  carry : c = 0 ∨ c = bit B.d
  sum : Q+y = 2*B.base+bit B.k-bit B.d+c
  deficits : Q-u+(y+1-v) = B.deficit r+c
  carried : c = bit B.d → Limit Model y ∧ ∀ i, Q-u ≠ bit i
  isolated : ¬ Limit Model y → y = D.base+bit (D.k+1) ∧
    y ≤ D.fixed ∧ ∀ t, y < t → t ≤ D.fixed → ¬ Limit Model t

theorem projection (H : Minimal Model r u v) (B : Cell) (hr : B.Contains r) :
    ∃ D Q y c, Projection B D r u v Q y c := by
  obtain ⟨cut,one,vc,D,hv,_,paths,omegaLe⟩ := after_cutoff H B hr
  obtain ⟨pf,sf,bad⟩ := B.missing_deficit hr H.missing
  have eq := B.split_sum H.pair
  have ord := H.ordered
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have iv : Isolated Model v := by
    obtain ⟨mu,mv,uv,vu,e⟩ := H.pair
    exact missing_isolated modelClosed H.missing H.earlier
      (show Split Model r v u from ⟨mv,mu,vu,uv,by grind only⟩)
  obtain ⟨Q,mq,qhi,nb,sb,ab⟩ := B.upper_round iu.1 (by grind only)
  obtain ⟨R,mr,rhi,nj,sj,aj⟩ := B.upper_round iv.1 vc
  let y := R-1
  have yr : y+1 = R := by unfold y; grind only
  have my : OnMesh y B.d := mr.sub (OnMesh.one _)
  have yx : y ≤ B.base := by unfold Cell.cap at rhi; grind only
  have kd := B.kd
  have mp := (OnMesh.bit_self B.k).finer (show B.k ≤ B.d by omega)
  have qlo : B.base+bit B.k+bit B.d ≤ Q := by
    have := (mq.sub (B.base_mesh.add mp)).minimal (by grind only)
    grind only
  have sep : 0 < Q-y ∧ Q-y ≤ 1 := by
    have := bit_pos B.k
    have := bit_pos B.d
    by_cases a : R < Q
    · have := (mq.sub mr).minimal (by grind only); grind only
    · grind only
  let c := Q+y-(2*B.base+bit B.k-bit B.d)
  have sum : Q+y = 2*B.base+bit B.k-bit B.d+c := by unfold c; grind only
  have mc : OnMesh c B.d := by
    unfold c
    rw [show 2*B.base = B.base+B.base by grind only]
    exact (mq.add my).sub (((B.base_mesh.add B.base_mesh).add mp).sub (OnMesh.bit_self _))
  have ds : Q-u+(R-v) = B.deficit r+c := by grind only
  have carry := one_carry mc (by grind only) (by grind only)
  have pb : 0 < Q-u := by
    by_cases l : 0 < Q-u
    · exact l
    exact False.elim (bad (by rwa [show B.deficit r = R-v by grind only]))
  have pj : 0 < R-v := by
    by_cases l : 0 < R-v
    · exact l
    exact False.elim (bad (by rwa [show B.deficit r = Q-u by grind only]))
  have lq := round_up_limit iu.1 mq (by grind only) (by grind only)
  have exp := (isolated_mesh iu (by grind only)).2.1
  have fine : B.d < exponent u := by
    by_cases a : exponent u ≤ B.d
    · have := (mq.sub ((exp _).mpr a)).minimal pb; grind only
    · omega
  have half := bit_mono (show B.d+1 ≤ exponent u from fine)
  have := bit_twice B.d
  have interior : D.left < v := by
    have ne : D.left ≠ v := fun e => iv.2 (e ▸ D.left_limit)
    have := hv.1
    grind only
  have top := (D.bounds hv).2
  unfold Cell.left Cell.top at interior
  unfold Cell.top at top
  have sy := round_near D.g.1.1 my (by grind only) (by grind only) (by grind only)
  have before := (D.bounds hv).1
  have le := D.g.1.le sy (by grind only)
  have exactY : ¬ Limit Model y → y = D.base+bit (D.k+1) := by
    intro iso
    by_cases a : D.base+bit (D.k+1) < y
    · exact False.elim (iso (round_up_limit D.g.1.1 my (by grind only) a))
    · grind only
  refine ⟨D,Q,y,c,H,hr,hv,paths,mq,my,lq,sy,yx,qlo,qhi,sep,⟨pb,sb⟩,
    by rw [yr]; exact ⟨pj,sj⟩,carry,sum,by rw [yr]; exact ds,?_,?_⟩
  · intro e
    constructor
    · apply Classical.byContradiction
      intro iso
      have := exactY iso
      have align := (OnMesh.bit_self B.d).finer (show B.d ≤ exponent u by omega)
      have grid := align.sub ((mq.finer (by omega)).sub ((exp _).mpr (Nat.le_refl _)))
      have := grid.minimal (by grind only)
      grind only
    · intro i ei
      have di : B.d ≤ i := by
        by_cases a : i ≤ B.d
        · have := bit_mono a; grind only
        · omega
      have mk := ((OnMesh.bit_self B.d).finer di).sub (OnMesh.bit_self i)
      have aj' : Model (B.cap-(bit B.d-bit i+B.deficit r)) := by
        rwa [show bit B.d-bit i+B.deficit r = R-v by grind only]
      exact bad (trim_prefix B.base_mem B.g.2 mk (by grind only)
        (by grind only : 0 ≤ B.deficit r) (by grind only)
        (by have := bit_mono kd; have := bit_twice B.k; grind only) aj').1
  · intro iso
    have ey := exactY iso
    have := bit_twice D.k
    have := bit_mono D.kd
    refine ⟨ey,by unfold Cell.fixed; grind only,?_⟩
    intro t yt tb lim
    have := D.g.nextLimit.2.2.2 t (by have := bit_pos (D.k+1); grind only) (modelClosed lim) lim
    have := bit_pos D.d
    unfold Cell.fixed at tb
    grind only

end Pilot.Digit

-- 模块 Pilot.LimitTransfer



namespace Pilot.Digit
open Pilot.Exchange
variable {z T x f : Rat} {d k : Nat}

theorem half_tail_dom {i : Nat} {v : List Nat} (h : Valid (i+1) v) :
    Dom 0 0 ((i::v).map Nat.succ) v := by
  induction v generalizing i with
  | nil => exact True.intro
  | cons j js ih =>
    rw [List.map_cons]
    exact ⟨by have := h.1; omega,ih h.2⟩

theorem recover_at_limit (mt : Model T) (atT : OnMesh T (d+1))
    (lim : Limit Model z) (az : OnMesh z d) (lt : T < z)
    (pos : 0 < f) (sm : f < bit d) (m : Model (T+1-f/2)) :
    Model (z+1-f) := by
  have dy := deficit_dyadic mt m
  have df := dy.add dy
  rw [show f/2+f/2=f by grind] at df
  obtain ⟨F,hF,eq⟩ := expansion df (by grind only) (by have := below_unit d; grind only)
  cases F with
  | nil => rw [value] at eq; grind only
  | cons i v =>
    have di := (finer_word hF (d := d) (by grind only)).1
    have gap := ((az.finer (Nat.le_succ _)).sub atT).minimal (by grind only)
    have := bit_mono di
    have zi := az.finer (show d ≤ i by omega)
    have dest := limit_sub_bit lim zi
    have hd := zi.sub (OnMesh.bit_self i)
    have eh : value ((i::v).map Nat.succ) = f/2 := by
      have := value_half (i::v)
      grind
    have vh := (valid_half hF).zero
    have bh : value ((i::v).map Nat.succ) ≤ bit (d+1) := by
      have := bit_twice d; grind
    have src := (model_test mt atT vh bh).mp (by rwa [eh])
    have tail := nested mt dest (by grind only) atT hd vh hF.2.zero bh
      (by have := value_lt hF.2; grind only) (half_tail_dom hF.2) src
    have run := (run_limit lim (by have := limit_ge_one lim; grind only)
      0 i v dest).mpr tail
    rw [← eq]
    exact (model_test (modelClosed lim) az hF (by grind only)).mpr run

theorem limit_transfer (mt : Model T) (atT : OnMesh T (d+1))
    (mx : Model x) (ax : OnMesh x d) (lim : Limit Model z) (lt : T < z) (le : z ≤ x)
    (pos : 0 < f) (sm : f < bit d) (m : Model (T+1-f/2)) :
    Model (x+1-f) := by
  obtain ⟨_,a,_,ma,_,sa,_,_,lo,hi,al⟩ := mesh_rounding (modelClosed lim) d
  have ax' : a ≤ x := by
    by_cases h : x < a
    · have := (ma.sub ax).minimal (by grind only)
      grind only
    · grind only
  have la : Limit Model a := by
    by_cases e : a = z
    · rwa [e]
    exact al (by grind only)
  have out := recover_at_limit mt atT la ma (by grind only) pos sm m
  exact move_deficit sa mx ax' ma ax (by grind only) (by grind only) (by grind only) out

theorem earlier_mesh (mt : Model T) (gx : Gap x k) (le : T ≤ x)
    (none : ∀ z, T < z → z ≤ x → ¬ Limit Model z) :
    ∃ i, Gap T i ∧ i ≤ k := by
  obtain ⟨i,g⟩ := gap_exists mt
  have lt : x < T+bit i := by
    by_cases h : T+bit i ≤ x
    · exact False.elim (none _ g.nextLimit.1 h g.nextLimit.2.2.1)
    · grind only
  obtain ⟨j,e⟩ := g.exhaust gx.1.2.1 le lt
  have eq := gx.unique (show Gap x (i+j) by rw [e]; exact g.chain_gap j)
  exact ⟨i,g,by omega⟩

end Pilot.Digit

-- 模块 Pilot.Transfer



namespace Pilot.Digit
open Pilot.Exchange
variable {r u v Q y c ξ T : Rat} {B D : Cell}

theorem Cell.nonwall_transfer (B : Cell) (mt : OnMesh (T+1) (B.d+1))
    (nw : ¬ Wall (T+1)) (lt : T < B.base+bit (B.k+1))
    (pf : 0 < B.deficit r) (sf : B.deficit r < bit B.d)
    (m : Model (T+1-B.deficit r/2)) : Model (B.cap-B.deficit r) := by
  have := bit_twice B.d
  have lim := round_up_limit m mt (by grind) (by grind)
  obtain ⟨L,h⟩ := Cell.end_exists lim nw
  have data := L.support h mt (by grind) (by grind) m
  have cl := (L.end_bounds h).1
  unfold Cell.cap at cl
  have le : L.base ≤ B.base := by
    by_cases l : B.base < L.base
    · have := B.g.1.le L.base_mem l; grind only
    · grind only
  have w := data.width
  have := bit_mono (show L.d ≤ B.d by omega)
  have supp := data.base
  rw [show 2*(B.deficit r/2) = B.deficit r by grind] at supp
  exact move_deficit L.base_mem B.base_mem le L.base_mesh B.base_mesh
    (by grind only) (by grind only) (by grind only) supp

structure TransferData (B : Cell) (Q y c ξ T : Rat) : Prop where
  member : Model T
  lower : T ≤ B.base
  none : ∀ z, T < z → z ≤ B.base → ¬ Limit Model z
  align : OnMesh T (B.d-1)
  sum : ξ+y = 2*T+c
  shift : Q-ξ = 2*(B.base-T)+bit B.k-bit B.d
  odd : OnMesh (Q-ξ+bit B.d) (B.d-1)
  off : ¬ OnMesh (Q-ξ) (B.d-1)

theorem Projection.transfer (P : Projection B D r u v Q y c)
    (grid : OnMesh ξ B.d) (lo : y < ξ) (hi : ξ < Q) (ms : Model (ξ-(Q-u))) :
    TransferData B Q y c ξ ((ξ+y-c)/2) := by
  let T := (ξ+y-c)/2
  have sum : ξ+y = 2*T+c := by unfold T; grind
  have shift : Q-ξ = 2*(B.base-T)+bit B.k-bit B.d := by
    have := P.sum; grind only
  have ac : OnMesh c B.d := by
    rcases P.carry with h|h
    · rw [h]; exact OnMesh.integer 0 _
    · rw [h]; exact OnMesh.bit_self _
  have atT : OnMesh T (B.d+1) := ((grid.add P.my).sub ac).half
  have lo' := (grid.sub P.my).minimal (by grind only)
  have hi' := (P.mq.sub grid).minimal (by grind only)
  have sep := P.sep
  have pb := P.first
  have pj := P.second
  have eq := P.pair.pair.2.2.2.2
  have := P.deficits
  have earlier : Model (T+1-B.deficit r/2) :=
    P.pair.earlier ms P.pair.pair.2.1 (by grind only) (by grind only)
      (by grind) (by grind)
  obtain ⟨pf,sf,bad⟩ := B.missing_deficit P.outBlock P.pair.missing
  have := bit_twice B.k
  have := bit_pos B.d
  have lt : T < B.base+bit (B.k+1) := by grind only
  have m : Model T := by
    by_cases h : Wall (T+1)
    · unfold Wall at h
      rwa [show T+1-1=T by grind only] at h
    exact False.elim (bad (B.nonwall_transfer (atT.add (OnMesh.one _)) h lt pf sf earlier))
  have lower : T ≤ B.base := by
    by_cases h : B.base < T
    · have := B.g.1.le m h; grind only
    · grind only
  have none : ∀ z, T < z → z ≤ B.base → ¬ Limit Model z := by
    intro z tz zx lim
    exact bad (limit_transfer m atT B.base_mem B.base_mesh lim tz zx pf sf earlier)
  obtain ⟨i,g,ik⟩ := earlier_mesh m B.g lower none
  have kd := B.kd
  have co : B.k ≤ B.d-1 := by omega
  have align := g.2.finer (show i ≤ B.d-1 by omega)
  have a := (B.g.2.finer co).sub align
  have odd : OnMesh (Q-ξ+bit B.d) (B.d-1) := by
    rw [show Q-ξ+bit B.d = (B.base-T)+(B.base-T)+bit B.k by grind only]
    exact (a.add a).add ((OnMesh.bit_self _).finer co)
  refine ⟨m,lower,none,align,sum,shift,odd,?_⟩
  intro even
  have := (odd.sub even).minimal (by grind only)
  have := bit_lt (show B.d-1 < B.d by omega)
  grind only

end Pilot.Digit

-- 模块 Pilot.Descent




namespace Pilot.Digit
open Pilot.Exchange

variable {q a G r t u v y Q c : Rat} {d : Nat} {B D : Cell}

def Anchor (q a G : Rat) (d : Nat) (t : Rat) : Prop :=
  OnMesh t d ∧ a < t ∧ t < q ∧ Model (t-G)

structure Restrictions (q a G : Rat) (d : Nat) : Prop where
  off : ∀ {t}, Anchor q a G d t → ¬ OnMesh (q-t) (d-1)
  room : ∀ {t}, Anchor q a G d t → OnMesh t (d-1) → 3*bit d ≤ t-a
  spacing : ∀ {t z}, Anchor q a G d t → Anchor q a G d z → z < t → 4*bit d ≤ t-z

def Midpoint (q a G : Rat) (d : Nat) : Prop :=
  ¬ Model ((q+a)/2) ∨
    (Limit Model a ∧ ¬ Limit Model ((q+a)/2) ∧
      ¬ Model ((q+a)/2-bit d/2) ∧ ∀ i, G ≠ bit i)

def PathBound (q a G : Rat) : Prop :=
  ¬ Limit Model a → ∃ b, a ≤ b ∧
    (∀ t, a < t → t ≤ b → ¬ Limit Model t) ∧
    ∀ n, path A (n+1) (q-G) ≤ path A n b

structure Descent (r q a G : Rat) (d : Nat) : Prop where
  early : Earlier Model r
  upper : q < r
  high : Limit Model q
  low : Model a
  mq : OnMesh q d
  ma : OnMesh a d
  sep : 3*bit d ≤ q-a
  dist : q-a ≤ 1
  pos : 0 < G
  small : G < bit d
  supp : Model (q-G)
  mid : Midpoint q a G d
  rules : Restrictions q a G d
  paths : PathBound q a G

theorem Projection.rules (P : Projection B D r u v Q y c) :
    Restrictions Q y (Q-u) B.d := by
  have kd := B.kd
  have db := double_bit (d := B.d) (by omega)
  have ca := P.carry
  have := bit_pos B.d
  constructor
  · rintro t ⟨mt,lo,hi,s⟩
    exact (P.transfer mt lo hi s).off
  · rintro t ⟨mt,lo,hi,s⟩ m
    have R := P.transfer mt lo hi s
    have h := (m.sub R.align).minimal (by grind)
    grind
  · rintro t z ⟨mt,lt,ht,st⟩ ⟨mz,lz,hz,sz⟩ zt
    have T := P.transfer mt lt ht st
    have Z := P.transfer mz lz hz sz
    have h := (T.align.sub Z.align).minimal (by grind)
    grind

theorem Projection.midpoint (P : Projection B D r u v Q y c) :
    Midpoint Q y (Q-u) B.d := by
  have eq := P.sum
  have := bit_twice B.k
  have := bit_mono B.kd
  have := bit_pos B.d
  have gap : ¬ Model (B.base+bit (B.k+1)-bit B.d/2) := by
    intro m
    have := B.g.1.le m (by grind)
    grind
  rcases P.carry with z|w
  · left
    rwa [show (Q+y)/2 = B.base+bit (B.k+1)-bit B.d/2 by grind]
  · right
    rw [show (Q+y)/2 = B.base+bit (B.k+1) by grind]
    exact ⟨(P.carried w).1,pred_not_limit B.g.1.2,gap,(P.carried w).2⟩

theorem Projection.start (P : Projection B D r u v Q y c) :
    Descent r Q y (Q-u) B.d := by
  have lo := P.qlo
  have hi := P.qhi
  have := P.yx
  have := bit_twice B.k
  have := bit_mono B.kd
  have qr : Q < r := by
    have ne : B.left ≠ r := fun e => P.pair.missing (e ▸ B.left_mem)
    have h := P.outBlock.1
    unfold Cell.left Cell.top at ne h
    unfold Cell.cap at hi
    grind only
  refine ⟨P.pair.earlier,qr,P.lq,P.sy,P.mq,P.my,by grind only,P.sep.2,
    P.first.1,P.first.2,?_,P.midpoint,P.rules,?_⟩
  · rw [show Q-(Q-u)=u by grind only]; exact P.pair.pair.1
  · intro iso
    rw [show Q-(Q-u)=u by grind only]
    exact ⟨D.fixed,(P.isolated iso).2.1,(P.isolated iso).2.2,P.paths⟩



theorem midpoint_no_wall (early : Earlier Model r) (qr : q < r)
    (ma : Model a) (aq : a < q) (dist : q-a ≤ 1) (mid : Midpoint q a G d) :
    ¬ Wall q := by
  intro wall
  have mw : Model (q-1) := wall
  rcases mid with miss|⟨la,nl,_⟩
  · exact miss (early mw ma (by grind only) (by grind only) (by grind) (by grind))
  apply nl
  intro z lt
  obtain ⟨b,mb,lb,ba⟩ := la (max (q-2) (2*z-q)) (by grind)
  exact ⟨(q+b)/2,early mw mb (by grind) (by grind) (by grind) (by grind),
    by grind,by grind⟩

theorem Descent.nonwall (S : Descent r q a G d) : ¬ Wall q :=
  midpoint_no_wall S.early S.upper S.low
    (by have := S.sep; have := bit_pos d; grind only) S.dist S.mid

end Pilot.Digit

-- 模块 Pilot.Lifting



namespace Pilot.Digit
open Pilot.Exchange

variable {q a G r t z : Rat} {d : Nat} {B : Cell}

theorem Cell.length_eq (B : Cell) : B.edge-B.left = bit (B.d+1) := by
  have := bit_twice B.d
  unfold edge left
  grind only

theorem Cell.slope (B : Cell) (t z : Rat) :
    B.child t-B.child z = 2*(t-z) := by unfold child; grind only

theorem Cell.pull (B : Cell) (h : B.EndsAt q) (lo : B.left ≤ a)
    (wd : B.d ≤ d) (ma : OnMesh a (d+1)) (small : G < bit (d+1)) (pos : 0 < G)
    (an : Anchor (B.child q) (B.child a) (2*G) d t) :
    ∃ s, B.child s = t ∧ Anchor q a G (d+1) s := by
  obtain ⟨mt,at',tq,m⟩ := an
  let s := (t+1+B.fixed)/2
  have e : B.child s = t := by unfold child s; grind
  have ms := B.mesh_back wd (show OnMesh (B.child s) d by rwa [e])
  have := B.slope s a
  have := B.slope q s
  have sa := (ms.sub ma).minimal (by grind only)
  have := h.2
  have hs : B.Contains (s-G) := ⟨by grind only,by grind only⟩
  refine ⟨s,e,ms,by grind only,by grind only,(B.affine hs).mpr ?_⟩
  rw [show B.child (s-G)=t-2*G by have := B.slope s (s-G); grind only]
  exact m

theorem Descent.lift_rules (S : Descent r q a G (d+1))
    (h : B.EndsAt q) (lo : B.left ≤ a) :
    Restrictions (B.child q) (B.child a) (2*G) d := by
  have := B.end_index h S.mq
  have wd : B.d < d := by
    by_cases l : B.d < d
    · exact l
    have e : B.d = d := by omega
    have len := B.length_eq
    rw [e] at len
    have := bit_pos (d+1)
    have := S.sep
    have := h.2
    grind only
  have pull := fun {t} (an : Anchor (B.child q) (B.child a) (2*G) d t) =>
    B.pull h lo (by omega) S.ma S.small S.pos an
  have db := bit_twice d
  have idx : d-1+1=d := by omega
  constructor
  · intro t an even
    obtain ⟨s,e,anc⟩ := pull an
    apply S.rules.off anc
    have ev := even.half
    rw [idx,← e,B.slope,show 2*(q-s)/2=q-s by grind] at ev
    exact ev
  · intro t an align
    obtain ⟨s,e,anc⟩ := pull an
    rw [← e] at align
    have ms := B.mesh_back (by omega) align
    rw [idx] at ms
    have := S.rules.room anc ms
    rw [← e,B.slope]
    grind only
  · intro t z at' az zt
    obtain ⟨s,e,anc⟩ := pull at'
    obtain ⟨w,f,anw⟩ := pull az
    have := B.slope s w
    have := S.rules.spacing anc anw (by grind only)
    grind only

end Pilot.Digit

-- 模块 Pilot.Propagation




namespace Pilot.Digit
open Pilot.Exchange
variable {q a G r : Rat} {d : Nat} {B : Cell}

theorem Cell.at_left (B : Cell) : B.child B.left = B.cap-bit B.d := by
  have h := B.formula B.left
  unfold left at *
  grind only

theorem Cell.limit_forward (B : Cell) (lo : B.left ≤ a) (hi : a ≤ B.edge)
    (pos : 0 < B.base) (lim : Limit Model a) : Limit Model (B.child a) := by
  by_cases e : a = B.left
  · rw [e,B.at_left]
    exact B.cap_sub_limit pos
  exact (B.limit_child ⟨by grind only,hi⟩).mp lim

theorem Descent.aq (S : Descent r q a G d) : a < q := by
  have := bit_pos d
  have := S.sep
  grind only

theorem Descent.mid_step (S : Descent r q a G (d+1))
    (h : B.EndsAt q) (lo : B.left ≤ a) :
    Midpoint (B.child q) (B.child a) (2*G) d := by
  have := h.2
  have := S.aq
  have inside : B.Contains ((q+a)/2) := ⟨by grind,by grind⟩
  have ending : B.EndsAt ((q+a)/2) := ⟨by grind,by grind⟩
  have avg : (B.child q+B.child a)/2 = B.child ((q+a)/2) := by unfold Cell.child; grind
  unfold Midpoint
  rw [avg]
  rcases S.mid with absent|⟨lim,nlim,hole,many⟩
  · exact .inl (fun m => absent ((B.affine inside).mpr m))
  right
  have pos : 0 < B.base := by
    have nn := nonneg B.base_mem
    by_cases e : B.base = 0
    · have mm := (B.support h S.mq S.pos S.small S.supp).base
      unfold Cell.cap at mm
      rw [e] at mm
      have := S.pos
      obtain ⟨j,ej⟩ := (first_unit (by grind only)).mp mm
      have := bit_twice j
      exact False.elim (many (j+1) (by grind only))
    · grind only
  refine ⟨B.limit_forward lo (by grind only) pos lim,
    fun l => nlim ((B.limit_child ending).mpr l),?_,?_⟩
  · have := S.sep
    have := bit_pos (d+1)
    have := bit_twice d
    have hs : B.Contains ((q+a)/2-bit (d+1)/2) := ⟨by grind,by grind⟩
    rw [show B.child ((q+a)/2)-bit d/2 = B.child ((q+a)/2-bit (d+1)/2) by
      unfold Cell.child; grind]
    exact fun m => hole ((B.affine hs).mpr m)
  · intro i eq
    have := bit_twice i
    exact many (i+1) (by grind only)

theorem PathBound.forward (paths : PathBound q a G) (h : B.EndsAt q)
    (lo : B.left ≤ a) (aq : a < q) (pos : 0 < B.base) (inside : B.Contains (q-G)) :
    PathBound (B.child q) (B.child a) (2*G) := by
  intro iso
  have hi := h.2
  have no : ¬ Limit Model a := fun l => iso (B.limit_forward lo (by grind only) pos l)
  obtain ⟨b,ab,free,compare⟩ := paths no
  have lt : b < B.edge := by
    by_cases e : B.edge ≤ b
    · exact False.elim (free _ (by grind only) e B.edge_lim)
    · grind only
  have hb : B.Contains b := ⟨by grind only,lt⟩
  refine ⟨B.child b,by have := B.slope b a; grind only,?_,?_⟩
  · intro t l u lim
    let s := (t+1+B.fixed)/2
    have e : B.child s=t := by unfold Cell.child s; grind
    have := B.slope s a
    have := B.slope b s
    apply free s (by grind only) (by grind only)
    exact (B.limit_child (show B.EndsAt s from ⟨by grind only,by grind only⟩)).mpr (e.symm ▸ lim)
  · intro n
    have c := compare (n+1)
    change path A (n+1) (A (q-G)) ≤ path A n (A b) at c
    rw [A_on B inside,A_on B hb,show B.child (q-G)=B.child q-2*G by
      unfold Cell.child; grind only] at c
    exact c

theorem Descent.step (S : Descent r q a G (d+1)) (h : B.EndsAt q) (lo : B.left ≤ a) :
    Descent r (B.child q) (B.child a) (2*G) d := by
  have L := B.support h S.mq S.pos S.small S.supp
  have wd : B.d ≤ d := by have := L.width; omega
  have := B.end_bounds h
  have qr : B.child q < r := by have := S.upper; grind only
  have hi := h.2
  have := S.aq
  have low := (B.closed_affine lo (by grind only : a ≤ B.edge)).mp S.low
  have slope := B.slope q a
  have dbl := bit_twice d
  have dist : B.child q-B.child a ≤ 1 := by
    have := B.length_eq
    have := bit_twice B.d
    have := below_unit B.d
    grind only
  have mid := S.mid_step h lo
  have nw := midpoint_no_wall S.early qr low (by grind only) dist mid
  have pos : 0 < B.base := by
    have := limit_ge_one L.lim
    have := (B.end_bounds h).2.1
    unfold Cell.cap at this
    by_cases e : B.base ≤ 0
    · apply False.elim
      apply nw
      unfold Wall
      rw [show B.child q-1=0 by grind only]
      exact zero_model
    · grind only
  exact ⟨S.early,qr,L.lim,low,L.image,B.child_mesh wd S.ma,
    by have := S.sep; grind only,dist,by have := S.pos; grind only,
    by have := S.small; grind only,L.supported,mid,S.lift_rules h lo,
    S.paths.forward h lo S.aq pos ⟨by have := L.inside.1; grind only,L.inside.2⟩⟩

end Pilot.Digit

-- 模块 Pilot.Terminal



namespace Pilot.Digit
open Pilot.Exchange
variable {r q a G : Rat} {d : Nat} {B : Cell}

theorem Descent.terminal_shape (S : Descent r q a G d) (h : B.EndsAt q)
    (lo : a < B.left) :
    B.d+1=d ∧ B.d=B.k+1 ∧ q=B.edge ∧ 3*bit d ≤ B.left-a := by
  have L := B.support h S.mq S.pos S.small S.supp
  have := S.pos
  have := S.small
  have := bit_pos d
  have wd := L.width
  have bw := bit_mono (show B.d ≤ d by omega)
  have an : Anchor q a G d B.left :=
    ⟨L.left.finer (by omega),lo,h.1,B.edge_support (H := G) (by grind only) (by grind only) L.base⟩
  have room := S.rules.room an L.left
  have lt := h.1
  have e : q=B.edge := by
    by_cases eq : q=B.edge
    · exact eq
    have hi := h.2
    have extra := (L.extra (by grind only)).2
    have := bit_mono wd
    have := bit_twice B.d
    have m := B.edge_support (H := bit d+G) (by grind only) (by grind only)
      (by rwa [show 2*(bit d+G)=2*bit d+2*G by grind only])
    have az : Anchor q a G d (B.left-bit d) :=
      ⟨an.1.sub (OnMesh.bit_self d),by grind only,by grind only,
       by rwa [show B.left-bit d-G=B.left-(bit d+G) by grind only]⟩
    have := S.rules.spacing an az (by grind only)
    grind only
  have idx : B.d+1=d := by
    by_cases eq : B.d+1=d
    · exact eq
    apply False.elim
    apply S.rules.off an
    rw [e,B.length_eq]
    exact (OnMesh.bit_self _).finer (by omega)
  refine ⟨idx,?_,e,room⟩
  have kd := B.kd
  by_cases first : B.d=B.k+1
  · exact first
  let C : Cell := ⟨B.base,B.k,B.d-1,B.g,by omega⟩
  have dbl := double_bit (d := B.d) (by omega)
  have w := bit_twice B.d
  rw [idx] at w
  have eq : C.left = B.left-bit B.d := by
    change B.top-bit (B.d-1) = B.top-bit B.d-bit B.d
    grind only
  have mc := C.edge_support (H := G) (by grind only)
    (by change G ≤ bit (B.d-1); grind only) L.base
  have az : Anchor q a G d C.left :=
    ⟨C.left_mesh.finer (by change B.d-1 ≤ d; omega),by grind only,by grind only,mc⟩
  have := S.rules.spacing an az (by grind only)
  grind only



theorem terminal_positive (B : Cell) (idx : B.d+1=d) (first : B.d=B.k+1)
    (ma : Model a) (lo : B.base+bit d ≤ a) (hi : a ≤ B.cap-3*bit d) :
    0 < B.base := by
  have nn := nonneg B.base_mem
  by_cases z : B.base = 0
  · have ek := B.g.unique (show Gap B.base 0 by
      rw [z]
      have g := gap_exp zero_model
      rwa [exponent_zero] at g)
    have ed : d = 2 := by omega
    have cap : B.cap = B.base+1 := rfl
    have two := bit_twice 1
    have one := bit_twice 0
    rw [show bit 0=1 by rfl] at one
    rw [ed] at lo hi
    obtain ⟨j,ej⟩ := (first_unit (show a<1 by grind only)).mp ma
    cases j with
    | zero => rw [bit] at ej; grind only
    | succ j =>
      have := bit_mono (show 1≤j+1 by omega)
      grind only
  · grind only

theorem Descent.terminal (S : Descent r q a G d) (h : B.EndsAt q)
    (lo : a < B.left) : False := by
  obtain ⟨idx,first,e,room⟩ := S.terminal_shape h lo
  have w : bit B.d=2*bit d := by
    have dbl := bit_twice B.d
    rw [idx] at dbl
    grind only
  have left : B.left=B.cap := by
    unfold Cell.left Cell.top Cell.cap
    rw [first]
    grind only
  have len := B.length_eq
  rw [idx] at len
  have cap : B.cap=B.base+1 := rfl
  have := bit_pos d
  have := S.dist
  have := S.upper
  have pos := terminal_positive B idx first S.low (by grind only) (by grind only)
  have iso : ¬ Limit Model a := by
    intro lim
    rcases S.mid with miss|⟨_,_,hole,_⟩
    · have m : bit (B.k+1) = 2*bit d := by rwa [← first]
      apply miss
      exact S.early B.g.1.1 (limit_sub_bit lim S.ma)
        (by grind only) (by grind only) (by grind) (by grind)
    · apply hole
      exact S.early B.base_mem S.low (by grind only) (by grind only) (by grind) (by grind)
  obtain ⟨b,ab,free,p⟩ := S.paths iso
  have cmp : A (q-G) ≤ b := p 0
  have below : b < B.cap-bit B.d := by
    by_cases h' : B.cap-bit B.d ≤ b
    · exact False.elim (free _ (by grind only) h' (B.cap_sub_limit pos))
    · grind only
  have := S.pos
  have := S.small
  have inside : B.Contains (q-G) := ⟨by grind only,by grind only⟩
  rw [A_on B inside] at cmp
  have := B.slope (q-G) B.left
  have := B.at_left
  grind only


theorem Descent.impossible (S : Descent r q a G d) : False := by
  induction d generalizing q a G with
  | zero =>
    obtain ⟨B,h⟩ := Cell.end_exists S.high S.nonwall
    have := B.end_index h S.mq
    omega
  | succ d ih =>
    obtain ⟨B,h⟩ := Cell.end_exists S.high S.nonwall
    by_cases lo : B.left ≤ a
    · exact ih (S.step h lo)
    · exact S.terminal h (by grind only)

end Pilot.Digit

-- 模块 Pilot



namespace Pilot
open Digit Exchange



theorem modelObstruction (bad : ¬ ClosedUnderFusion Model) :
    ∃ r u v, Minimal Model r u v ∧ Isolated Model u ∧ Isolated Model v := by
  have ex : ∃ t x y, Split Model t x y ∧ ¬ Model t := by
    apply Classical.byContradiction
    intro h
    apply bad
    intro t x y pair
    exact Classical.byContradiction fun nt => h ⟨t,x,y,pair,nt⟩
  obtain ⟨r,u,v,H⟩ := modelMinimal ex
  have swap : Split Model r v u := by
    obtain ⟨mu,mv,uv,vu,eq⟩ := H.pair
    exact ⟨mv,mu,vu,uv,by grind only⟩
  exact ⟨r,u,v,H,missing_isolated modelClosed H.missing H.earlier H.pair,
    missing_isolated modelClosed H.missing H.earlier swap⟩



theorem modelExchange {A cap : Rat → Rat} {Wall : Rat → Prop} {e : Rat → Nat}
    {r u v β b x z l : Rat}
    (B : Blocks Model A cap Wall) (P : Precision Model A e)
    (H : Minimal Model r u v)
    (ib : Isolated Model β) (bp : 0 < β)
    (right : Split Model v β b) (bb : β ≤ b)
    (base : z+1 ≤ v) (upper : 2*r < x+l+2) (cutoff : l < u)
    (nx : NextLimit Model x l) (nz : NextLimit Model z (β + bit (e β))) :
    β < u ∧ (∀ n, path A (n+1) u ≤ path A n β) ∧
      bit (e β) / 2 < bit (e u) := by
  have iu := missing_isolated modelClosed H.missing H.earlier H.pair
  have eq := H.pair.2.2.2.2
  exact intervalExchange B P H iu ib bp right bb base (by grind only) cutoff nx nz


theorem conjecture_iff_model :
    Conjecture71 ↔ ∀ t, Model t ↔ Fusible t :=
  conjecture_iff_closure.trans model_eq_iff_closure.symm



theorem obstruction_of_failure (bad : ¬ Conjecture71) :
    ∃ r u v, Minimal Model r u v ∧ Isolated Model u ∧ Isolated Model v ∧
    ∃ B : Cell, B.Contains r ∧ B.left < r ∧ ¬ Model (A r) ∧
     ((∃ j, u = chain B.base B.k (j+1) ∧ B.k+(j+1) ≠ B.d) ∨
      (B.base + bit B.k < u ∧ ∃ D : Cell, D.Contains v ∧ D.fixed < u ∧
       (∀ n, path A (n+1) u ≤ path A n D.fixed) ∧ bit (D.d+1) < bit (exponent u))) := by
  obtain ⟨r,u,v,H,iu,iv⟩ := modelObstruction (fun h => bad (conjecture_of_closure h))
  exact ⟨r,u,v,H,iu,iv,choices H⟩

end Pilot

namespace Pilot
open Digit Exchange




theorem projected_failure (bad : ¬ Conjecture71) :
    ∃ (B D : Cell) (r u v Q y c : Rat), Projection B D r u v Q y c := by
  obtain ⟨r,u,v,H,_,_⟩ := modelObstruction (fun h => bad (conjecture_of_closure h))
  obtain ⟨B,hr,_⟩ := missing_cell H
  obtain ⟨D,Q,y,c,P⟩ := projection H B hr
  exact ⟨B,D,r,u,v,Q,y,c,P⟩

end Pilot

namespace Pilot
open Digit Exchange



theorem modelClosure : ClosedUnderFusion Model := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,u,v,H,_,_⟩ := modelObstruction bad
  obtain ⟨B,hr,_⟩ := missing_cell H
  obtain ⟨D,Q,y,c,P⟩ := projection H B hr
  exact P.start.impossible

theorem model_eq_fusible (t : Rat) : Model t ↔ Fusible t :=
  model_eq_iff_closure.mpr modelClosure t


theorem conjecture71 : Conjecture71 := conjecture_of_closure modelClosure

end Pilot

namespace Pilot
open Digit Exchange



theorem fusible_gap_and_steps {x : Rat} (fx : Fusible x) :
    (∃ m, HasGap Fusible x m) ∧ ∀ n, ∃ a, Steps Fusible x n a := by
  obtain ⟨k,g⟩ := gap_exists ((model_eq_fusible x).mpr fx)
  refine ⟨⟨bit (k+1),fx,bit_pos _,model_subset_fusible g.1.1,?_⟩,?_⟩
  · intro y fy lt
    exact g.1.le ((model_eq_fusible y).mpr fy) lt
  · intro n
    exact ⟨_,chain_steps g model_subset_fusible (fun t ft _ => (model_eq_fusible t).mpr ft) n⟩




theorem sectionSeven {x y a r : Rat} {j : Nat} (fx : Fusible x) (fy : Fusible y)
    (xy : x < y) (least : ∀ t, Fusible t → x < t → y ≤ t)
    (sa : Steps Fusible x (j+1) a) (fr : Fusible r)
    (lo : y+1-(y-x)/(2:Rat)^j ≤ r) (hi : r < y+1-(y-x)/(2:Rat)^(j+1)) :
    ∃ z, Fusible z ∧ x+1-(y-x)/(2:Rat)^j ≤ z ∧ z < x+1 ∧
      a < z+1 ∧ z < a+1 ∧ r = (a+z+1)/2 := by
  have eq : x+(y-x) = y := by grind only
  have gap : HasGap Fusible x (y-x) := ⟨fx,by grind only,by rwa [eq],by rwa [eq]⟩
  have half : (y-x)/(2:Rat)^(j+1) = (y-x)/(2:Rat)^j/2 := by
    rw [Rat.pow_succ]; grind
  rw [half] at hi
  obtain ⟨b,z,sb,⟨_,fz,bz,zb,val⟩,zl,zh⟩ :=
    conjecture71 x (y-x) gap j r fr (by grind only) (by grind only)
  have := sa.unique sb
  exact ⟨z,fz,zl,zh,by grind only,by grind only,by grind⟩

end Pilot


theorem ENX.every_fusible_is_meek : ENX.Statement :=
  ENX.statement_iff.mpr Pilot.conjecture71

namespace Pilot
open Digit

theorem model_eq_meek : ∀ r, Model r ↔ Meek r :=
  equality_by_initial_segment modelClosure (S := Fusible)
    (fun _ h => meek_fusible h) (fun _ h => h) Meek.base (fun _ _ _ => Meek.join)

theorem every_fusible_is_meek (r : Rat) : Fusible r ↔ Meek r :=
  (model_eq_fusible r).symm.trans (model_eq_meek r)

theorem internal_meek {X : Rat → Prop} (sub : ∀ t, X t → Fusible t)
    (base : ∀ j, X (1-bit j))
    (build : ∀ r a z, X a → X z → Allowed X r a z → X r) :
    ∀ r, Model r ↔ X r :=
  equality_by_initial_segment modelClosure (fun _ h => h) sub base build

end Pilot
