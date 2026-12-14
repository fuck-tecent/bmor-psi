import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.Records

section
/-!
The packed node checks of wanyank, Task6e0f1bf5168b5b9e6f14218d,
K17 and K26 (Apache-2.0).  Generate each job from its page, subwindow
and slot.  A job checks the lower and upper bounds together.
-/

noncomputable section
namespace PrimeAP.NodeCert

open CutSound.PagesQ9

structure Input where
  plan : Pilot.NodesPK.PlanP
  tab : Pilot.NodesL.Tab
  Xs : List ℕ
  R1s : List ℕ
  P : Plan
  tl : ℕ → ℕ
  th : ℕ → ℕ
  rows : List (ℕ × List ℕ)

def pairs (h : ℕ) : List (ℕ × List ℕ) :=
  (List.range h).map fun b => (b, [b, b+h])

def singles (h : ℕ) : List (ℕ × List ℕ) :=
  (List.range (2*h)).map fun x => (x % h, [x])

structure Job where
  g : ℕ
  gb : ℕ
  nn : ℕ
  nr : ℕ
  b : ℕ
  xs : List ℕ

def stride (A : Input) : ℕ := 2 ^ A.plan.h - 5

def chunks (A : Input) (g : ℕ) : ℕ :=
  (min (A.P.st * (g+1)) (A.P.N+1) - A.P.st*g + stride A - 1) / stride A

def job (A : Input) (g s : ℕ) (r : ℕ × List ℕ) : Job :=
  let gb := A.P.st * g + stride A * s
  let nn := min (stride A) (min (A.P.st * (g+1)) (A.P.N + 1) - gb)
  ⟨g, gb, nn, nn+5, r.1, r.2⟩

def jobs (A : Input) : List Job :=
  (List.range A.P.G).flatMap fun g =>
    (List.range (chunks A g)).flatMap fun s =>
      A.rows.map (job A g s)

def test (A : Input) (w : Job) : Bool :=
  let a := 96 * (w.gb - gBase A.P w.g)
  let b := 96 * w.nn
  Pilot.NodesPK.chkWordP A.plan A.tab A.Xs A.R1s w.gb w.nn w.nr w.b w.xs
    (Pilot.CheckP.fldAt a b (A.tl w.g)) (Pilot.CheckP.fldAt a b (A.th w.g))

def check (A : Input) (i : ℕ) : Bool :=
  test A ((jobs A).getD i ⟨0,0,0,0,0,[]⟩)

def Run (A : Input) (i n : ℕ) : Prop :=
  ∀ j < n, check A (i+j) = true

theorem unit {A : Input} {i : ℕ} (h : check A i = true) : Run A i 1 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact h

theorem join {A : Input} {i n m : ℕ} (u : Run A i n) (v : Run A (i+n) m) : Run A i (n+m) := by
  intro j hj
  by_cases h : j < n
  · exact u j h
  · have e : i+j = i+n+(j-n) := by omega
    rw [e]
    exact v (j-n) (by omega)

theorem run_all {A : Input} (h : Run A 0 (jobs A).length) :
    ∀ w ∈ jobs A, test A w = true := by
  intro w hw
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hw
  have hs := h i hi
  simpa only [check, Nat.zero_add, List.getD, List.getElem?_eq_getElem hi,
    Option.getD_some, e] using hs

theorem job_mem {A : Input} {g s : ℕ} (hg : g < A.P.G) (hs : s < chunks A g)
    {r : ℕ × List ℕ} (hr : r ∈ A.rows) : job A g s r ∈ jobs A :=
  List.mem_flatMap.mpr ⟨g,List.mem_range.mpr hg,
    List.mem_flatMap.mpr ⟨s,List.mem_range.mpr hs, List.mem_map.mpr ⟨r,hr,rfl⟩⟩⟩

theorem chunks_cover (A : Input) (hh : 0 < stride A) (g : ℕ) :
    min (A.P.st * (g+1)) (A.P.N+1) ≤ A.P.st*g + stride A * chunks A g := by
  let u := min (A.P.st * (g+1)) (A.P.N+1) - A.P.st*g + stride A - 1
  have ht := Nat.div_add_mod u (stride A)
  have hm := Nat.mod_lt u hh
  change _ ≤ A.P.st*g + stride A * (u / stride A)
  unfold u at *
  omega

def Slots (A : Input) (p : Pilot.NodesPK.ParamsP) : Prop :=
  ∀ r ∈ A.rows, r.1 < p.hs ∧
    ∀ c < r.2.length, r.2.getD c 0 < A.tab.nc ∧ p.slot.getD (r.2.getD c 0) 0 = r.1

def Covered (A : Input) : Prop :=
  ∀ x < A.tab.nc, ∃ r ∈ A.rows, x ∈ r.2

theorem slots_of {A : Input} {p : Pilot.NodesPK.ParamsP} (hs : Slots A p) :
    ∀ w ∈ jobs A, w.b < p.hs ∧
      ∀ c < w.xs.length, w.xs.getD c 0 < A.tab.nc ∧ p.slot.getD (w.xs.getD c 0) 0 = w.b := by
  intro w hw
  obtain ⟨g,_,hu⟩ := List.mem_flatMap.mp hw
  obtain ⟨s,_,hv⟩ := List.mem_flatMap.mp hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact hs r hr

theorem cover_of {A : Input} (hc : Covered A) :
    ∀ x < A.tab.nc, ∀ g < A.P.G, ∀ s < chunks A g, ∃ w ∈ jobs A,
      x ∈ w.xs ∧ w.g = g ∧ w.gb = A.P.st*g + stride A*s ∧
      w.nn = min (stride A) (min (A.P.st*(g+1)) (A.P.N+1) - (A.P.st*g + stride A*s)) := by
  intro x hx g hg s hs
  obtain ⟨r,hr,hm⟩ := hc x hx
  exact ⟨job A g s r, job_mem hg hs hr, hm, rfl, rfl, rfl⟩

end PrimeAP.NodeCert
end
end

section
/-!
Soundness of the generated job table.  The two-component case of
wanyank's node certificates, Task6e0f1bf5168b5b9e6f14218d K17 and K26
(Apache-2.0), with class pairing and window coverage shared by all moduli.
-/

noncomputable section
namespace PrimeAP.NodeCert

def asWord (w : Job) : NdG.ChkW := ⟨w.g,w.gb,w.nn,w.nr,w.b,w.xs⟩

variable {A : Input} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
  {q Kc KA X D : ℕ}

abbrev Recs (A : Input) (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) : Prop :=
  ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ, CutSound.BridgeP.LanesOKP p (p.outs o) d →
    ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < A.tab.J, NdG.RecP p o A.plan A.Xs k j

abbrev First (A : Input) (p : Pilot.NodesPK.ParamsP) (o : List Pilot.Check95.WR) : Prop :=
  ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ, CutSound.BridgeP.LanesOKP p (p.outs o) d →
    ∀ j < A.tab.J, NdG.REC1 p o A.tab A.plan A.R1s j

theorem first (A : Input) (C : NdG.NdCtx q p A.tab A.plan A.P Kc KA)
    (hs : 3 ≤ p.hs) (hj : A.tab.J = 2)
    (hs0 : A.plan.src1.getD 0 (0,0) = (0,0))
    (hs1 : A.plan.src1.getD 1 (0,0) = (0,1))
    (hp : A.plan.hs = p.hs)
    (hb : A.R1s.getD 0 0 = Pilot.NodesU.catW (256 * p.hs)
      [NdRec1G.RB p o A.tab 0,NdRec1G.RB p o A.tab 1]) :
    First A p o := by
  intro d hd j hj'
  have h := NdRec1G.rec1_pair C hs hd (R1s := A.R1s) (i := 0) (j1 := 0) (j2 := 1)
    (by omega) (by omega) hs0 hs1 hp hb
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact h.1
  · exact h.2

theorem facts (hrec : Recs A p o) (hfirst : First A p o) (hr : Run A 0 (jobs A).length)
    (hs : Slots A p) (hc : Covered A) (hh : 0 < stride A) :
    NdG.NdFacts p o A.tab A.plan A.Xs A.R1s A.P A.tl A.th ((jobs A).map asWord) (stride A)
      (chunks A) := by
  refine ⟨hrec,hfirst,?_,?_,?_,fun g _ => chunks_cover A hh g,hh⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact ⟨_,_,rfl,rfl,run_all hr z hz⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact slots_of hs z hz
  · intro x hx g hg s hs'
    obtain ⟨w,hw,he⟩ := cover_of hc x hx g hg s hs'
    exact ⟨asWord w,List.mem_map.mpr ⟨w,hw,rfl⟩,he⟩

theorem sound (A : Input) (C : NdG.NdCtx q p A.tab A.plan A.P Kc KA)
    (hrec : Recs A p o) (hfirst : First A p o) (hr : Run A 0 (jobs A).length)
    (hs : Slots A p) (hc : Covered A)
    (o1 : PagesQ9.O1 X A.P) (o2 : PagesIfaceQ.O2q q A.P D A.tl A.th) :
    BridgeP.NodeSoundP X p o D := by
  have he : 2^3 ≤ (2:ℕ)^A.plan.h := Nat.pow_le_pow_right (by decide) C.ph3
  have hh : 0 < stride A := by unfold stride; omega
  exact NdG.nodeSound_of C (facts hrec hfirst hr hs hc hh) o1 o2

end PrimeAP.NodeCert
end
end

section
/-!
Joint checks for several independent slots. Based on the one-slot
verification of wanyank, Task6e0f1bf5168b5b9e6f14218d K15, K26 (Apache-2.0).
Each additional class contributes one 96-bit field to each window lane.
Start states are stored separately in a small checked word.
-/

noncomputable section
namespace PrimeAP.NodePack
open CutSound Finset NodeCert Pilot.NodesPK NdG PagesPKChk

abbrev Row := ℕ × List ℕ

def classes (rs : List Row) : List ℕ := rs.flatMap Prod.snd

def chunk (A : Input) (n i : ℕ) : List Row :=
  (A.rows.drop (i*n)).take n

def metaRows (A : Input) (n : ℕ) : Input :=
  { A with rows := (List.range ((A.rows.length+n-1)/n)).map fun i =>
    (i,classes (chunk A n i)) }

def merge (f : Row → ℕ) : List Row → ℕ
  | [] => 0
  | x :: xs => f x + (merge f xs <<< (96*x.2.length))

def window (A : Input) (w : Job) (rs : List Row) (k : ℕ) : ℕ :=
  merge (fun r => clsWP A.plan A.tab A.Xs w.gb w.nr k r.1 r.2) rs

def wins (A : Input) (w : Job) (rs : List Row) : List ℕ :=
  (List.range 6).map fun i => window A w rs (i+2)

def states (A : Input) (w : Job) (rs : List Row) : List ℕ :=
  rs.flatMap fun r => r.2.map (stP A.plan A.tab A.Xs A.R1s w.gb r.1)

def box (xs : List ℕ) : ℕ :=
  if xs.all (fun x => Nat.blt x (1 <<< 10752)) then Pilot.NodesU.catW 10752 xs
  else 1 <<< (10752 * xs.length)

def unbox (m x : ℕ) : List ℕ :=
  (List.range m).map fun i => Pilot.NodesU.fld 10752 i x

def batch (A : Input) (n : ℕ) (w : Job) (x : ℕ) : Bool :=
  let p := A.plan
  let a := 96 * (w.gb - CutSound.PagesQ9.gBase A.P w.g)
  let b := 96 * w.nn
  let tl := Pilot.CheckP.fldAt a b (A.tl w.g)
  let th := Pilot.CheckP.fldAt a b (A.th w.g)
  Nat.blt x (1 <<< (10752*w.xs.length)) &&
    Pilot.NodesU.lanesBelow 96 ((1 <<< p.h) - 5) 90 tl &&
    Pilot.NodesU.lanesBelow 96 ((1 <<< p.h) - 5) 90 th &&
    Nat.ble (w.nn+5) w.nr && Nat.ble (w.gb+w.nr) p.nW && Nat.ble w.nr (1 <<< p.h) &&
    Nat.ble (96*w.xs.length+16) p.L &&
    classOKP p w.nn (p.Wb0+w.gb) (unbox w.xs.length x)
      (wins A w (chunk A n w.b)) tl th

def atJob (A : Input) (n i : ℕ) : Job :=
  (jobs (metaRows A n)).getD i ⟨0,0,0,0,0,[]⟩

def init (A : Input) (n : ℕ) (w : Job) : ℕ :=
  box (states A w (chunk A n w.b))

def verify (A : Input) (n : ℕ) (w : Job) : Bool :=
  batch A n w (init A n w)

def Run (A : Input) (n i m : ℕ) : Prop :=
  ∀ j < m, verify A n (atJob A n (i+j)) = true

abbrev Stored (A : Input) (n i : ℕ) := {x : ℕ // x = init A n (atJob A n i)}

theorem stored {A : Input} {n i : ℕ} (s : Stored A n i)
    (h : batch A n (atJob A n i) s.val = true) : Run A n i 1 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  rw [s.property] at h
  exact h

theorem join {A : Input} {n i m l : ℕ} (u : Run A n i m) (v : Run A n (i+m) l) :
    Run A n i (m+l) := by
  intro j hj
  by_cases h : j < m
  · exact u j h
  · rw [show i+j = i+m+(j-m) by omega]
    exact v (j-m) (by omega)

theorem all_jobs {A : Input} {n : ℕ} (h : Run A n 0 (jobs (metaRows A n)).length) :
    ∀ w ∈ jobs (metaRows A n), verify A n w = true := by
  intro w hw
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hw
  have hs := h i hi
  simpa only [atJob,Nat.zero_add,List.getD,List.getElem?_eq_getElem hi,Option.getD_some,e] using hs

theorem xs_eq {A : Input} {n : ℕ} {w : Job} (hw : w ∈ jobs (metaRows A n)) :
    w.xs = classes (chunk A n w.b) := by
  obtain ⟨g,_,hu⟩ := List.mem_flatMap.mp hw
  obtain ⟨s,_,hv⟩ := List.mem_flatMap.mp hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem mem_chunk {A : Input} {n i : ℕ} {r : Row} (h : r ∈ chunk A n i) : r ∈ A.rows :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem unbox_eq {xs : List ℕ} (h : box xs < 2^(10752*xs.length)) :
    unbox xs.length (box xs) = xs := by
  unfold box at h ⊢
  split at h
  · rename_i e
    rw [ite_eq_left e]
    have hx : ∀ x ∈ xs, x < 2^10752 := by
      intro x hm
      simpa only [Nat.blt_eq, Nat.one_shiftLeft] using (List.all_eq_true.mp e x hm)
    apply List.ext_getElem (by simp [unbox])
    intro i hu hi
    rw [← List.getD_eq_getElem _ 0 hu,← List.getD_eq_getElem _ 0 hi]
    unfold unbox
    rw [PagesL1b.getD_map_range _ _ hi,PagesU1.fld_catW hx hi]
  · rw [Nat.one_shiftLeft] at h
    exact (Nat.lt_irrefl _ h).elim

theorem states_len (A : Input) (w : Job) (rs : List Row) :
    (states A w rs).length = (classes rs).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [states,classes,List.flatMap_cons,List.length_append,List.length_map] at ih ⊢
    rw [ih]

theorem win_append (p : Pilot.NodesPK.ParamsP) (t : Pilot.NodesL.Tab)
    (L n nr Wb k : ℕ) (xs ys : List ℕ) :
    winK L n (xs++ys).length (phiT (GX p t (xs++ys)) nr Wb) k =
      winK L n xs.length (phiT (GX p t xs) nr Wb) k +
      (winK L n ys.length (phiT (GX p t ys) nr Wb) k <<< (96*xs.length)) := by
  unfold winK pkF Word.packed Word.word
  rw [Nat.shiftLeft_eq,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [List.length_append, Finset.sum_range_add, add_mul]
  congr 1
  · apply congrArg (· * _)
    apply Finset.sum_congr rfl
    intro c hc
    unfold phiT GX
    rw [List.getD_append _ _ _ _ (mem_range.mp hc)]
  · rw [mul_right_comm]
    apply congrArg (· * _)
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    unfold phiT GX
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left,
      pow_add, pow_mul]
    ring

variable {A : Input} {p : Pilot.NodesPK.ParamsP} {o : List Pilot.Check95.WR}
  {q Kc KA X D n : ℕ} {d : ℕ → ℕ → ℕ → ℕ → ℤ}

theorem window_eq (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) (hs : Slots A p)
    (w : Job) (hgn : w.gb+w.nr ≤ A.plan.nW) (hnr : w.nr ≤ 2^A.plan.h)
    (rs : List Row) (hrs : ∀ r ∈ rs, r ∈ A.rows) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 7) :
    window A w rs k = winK A.plan.L (2^A.plan.h) (classes rs).length
      (phiT (GX p A.tab (classes rs)) w.nr (A.plan.Wb0+w.gb)) k := by
  induction rs with
  | nil => simp [window,merge,classes,winK,pkF,Word.packed,Word.word]
  | cons r rs ih =>
    have hm := hs r (hrs r List.mem_cons_self)
    change clsWP A.plan A.tab A.Xs w.gb w.nr k r.1 r.2 +
      (window A w rs k <<< (96*r.2.length)) =
      winK _ _ (r.2 ++ classes rs).length
        (phiT (GX p A.tab (r.2 ++ classes rs)) _ _) _
    rw [win_append,clsG C hl (hr d hl k hk hk') hk hk' hm.1 hm.2 hgn hnr,
      ih (fun s hs => hrs s (List.mem_cons_of_mem _ hs))]

theorem state_at (A : Input) (w : Job) (rs : List Row) (c : ℕ) (hc : c < (classes rs).length) :
    ∃ r ∈ rs, ∃ j < r.2.length, (classes rs).getD c 0 = r.2.getD j 0 ∧
      (states A w rs).getD c 0 = stP A.plan A.tab A.Xs A.R1s w.gb r.1 (r.2.getD j 0) := by
  induction rs generalizing c with
  | nil => simp [classes] at hc
  | cons r rs ih =>
    have hcl : classes (r::rs) = r.2 ++ classes rs := rfl
    have hst : states A w (r::rs) =
        r.2.map (stP A.plan A.tab A.Xs A.R1s w.gb r.1) ++ states A w rs := rfl
    rw [hcl,List.length_append] at hc
    rw [hcl,hst]
    by_cases h : c < r.2.length
    · refine ⟨r,List.mem_cons_self,c,h,List.getD_append _ _ _ _ h,?_⟩
      rw [List.getD_append _ _ _ _ (by rwa [List.length_map]),PagesL2.getD_map_lt _ _ _ _ _ h]
    · obtain ⟨s,hs,j,hj,hx,hv⟩ := ih (c-r.2.length) (by omega)
      refine ⟨s,List.mem_cons_of_mem _ hs,j,hj,?_,?_⟩
      · rw [List.getD_append_right _ _ _ _ (by omega)]
        exact hx
      · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega),List.length_map]
        exact hv

theorem state_match (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hf : First A p o) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (hs : Slots A p) {w : Job} (hw : w ∈ jobs (metaRows A n)) (hgn : w.gb ≤ A.plan.nW)
    (c : ℕ) (hc : c < w.xs.length) : w.xs.getD c 0 < A.tab.nc ∧
      PagesU5.StOK (PagesPKCls.gS (GX p A.tab w.xs c))
        ((states A w (chunk A n w.b)).getD c 0) (A.plan.Wb0+w.gb) := by
  have he := xs_eq hw
  rw [he] at hc
  obtain ⟨r,hrr,j,hj,hx,hv⟩ := state_at A w (chunk A n w.b) c hc
  have hh := hs r (mem_chunk hrr)
  have h := stG C (hr d hl) (hf d hl) hl (xs := r.2) (c := j) hh.1 (hh.2 j hj) hgn
  unfold GX at h ⊢
  rw [he,hx,hv]
  exact ⟨(hh.2 j hj).1,h⟩

theorem wins_eq (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d) (hs : Slots A p)
    {w : Job} (hw : w ∈ jobs (metaRows A n)) (hgn : w.gb+w.nr ≤ A.plan.nW)
    (hnr : w.nr ≤ 2^A.plan.h) :
    let V := winK A.plan.L (2^A.plan.h) w.xs.length
      (phiT (GX p A.tab w.xs) w.nr (A.plan.Wb0+w.gb))
    wins A w (chunk A n w.b) = [V 2,V 3,V 4,V 5,V 6,V 7] := by
  rw [xs_eq hw]
  let R := chunk A n w.b
  have he := window_eq C hr hl hs w hgn hnr R (fun _ h => mem_chunk h)
  change [window A w R 2,window A w R 3,window A w R 4,window A w R 5,window A w R 6,window A w R 7] = _
  rw [he 2 (by decide) (by decide),he 3 (by decide) (by decide),he 4 (by decide) (by decide),
    he 5 (by decide) (by decide),he 6 (by decide) (by decide),he 7 (by decide) (by decide)]

open CutSound.Word

theorem valid_job (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hf : First A p o) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (hs : Slots A p) {w : Job} (hw : w ∈ jobs (metaRows A n)) (hok : verify A n w = true) :
    let a := 96 * (w.gb - CutSound.PagesQ9.gBase A.P w.g)
    let b := 96 * w.nn
    let tl := Pilot.CheckP.fldAt a b (A.tl w.g)
    let th := Pilot.CheckP.fldAt a b (A.th w.g)
    ∀ c < w.xs.length, ∀ j < w.nn,
      (laneE 96 j tl : ℤ) - 2 ^ 89 ≤
        (Split.shortF (fun k i => (GX p A.tab w.xs c k i : ℤ)) (A.plan.Wb0+w.gb+4+j)).lo ∧
      (Split.shortF (fun k i => (GX p A.tab w.xs c k i : ℤ)) (A.plan.Wb0+w.gb+4+j)).hi ≤
        (laneE 96 j th : ℤ) - 2 ^ 89 := by
  simp only [verify,batch,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,Nat.one_shiftLeft] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hb,htl⟩,hth⟩,hnn⟩,hgn⟩,hnr⟩,hL⟩,hok⟩ := hok
  have hlen : (states A w (chunk A n w.b)).length = w.xs.length :=
    (states_len A w _).trans (congrArg List.length (xs_eq hw).symm)
  have he : unbox w.xs.length (init A n w) = states A w (chunk A n w.b) := by
    rw [← hlen]
    exact unbox_eq (by rw [hlen]; exact hb)
  rw [he] at hok
  have hgb : w.gb ≤ A.plan.nW := by omega
  have hWb : A.plan.Wb0+w.gb+2^A.plan.h ≤ 2^25 :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_left hgb _) _) C.hWtop
  have hst := state_match C hr hf hl hs hw hgb
  have h1 : ∀ c < w.xs.length, ∀ l < w.nr, GX p A.tab w.xs c 1 (A.plan.Wb0+w.gb+l) = 0 := by
    intro c hc l _
    rw [GX_cnt C le_rfl (by decide)]
    have e := C.hW1
    exact hl.high1 _ (by rw [C.ht]; exact (hst c hc).1) _ (by omega)
  have hD : ∀ c < w.xs.length, ∀ k l, l < w.nr →
      6 * GX p A.tab w.xs c k (A.plan.Wb0+w.gb+l) ≤ 2^33 := by
    intro c hc k l _
    exact GX_le C hl (hst c hc).1 (by omega)
  exact classOKP_sound (G := GX p A.tab w.xs) C.pS hlen hL (by have := C.pL; omega)
    C.ph3 C.ph16 hnn hnr hWb (fun c hc => (hst c hc).2) (wins_eq C hr hl hs hw hgn hnr)
    h1 hD (PagesU1.lanesBelow_spec (by decide) (by decide) htl)
    (PagesU1.lanesBelow_spec (by decide) (by decide) hth) hok

theorem one {A : Input} {n i : ℕ} (h : verify A n (atJob A n i) = true) :
    Run A n i 1 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  exact h

theorem node_at (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hf : First A p o) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (hs : Slots A p) {w : Job} (hw : w ∈ jobs (metaRows A n)) (hok : verify A n w = true)
    (hgb : CutSound.PagesQ9.gBase A.P w.g ≤ w.gb) {x : ℕ} (hx : x ∈ w.xs) :
    ∀ j < w.nn, NodeOK q A.P p.M A.tl A.th (A.tab.res.getD x 0) (w.gb+j) w.g := by
  obtain ⟨c,hc,hcx⟩ := mem_getD _ _ hx
  intro j hj
  obtain ⟨h1,h2⟩ := valid_job C hr hf hl hs hw hok c hc j hj
  rw [NdRecG.laneE_fldAt hj] at h1 h2
  have e : w.gb - CutSound.PagesQ9.gBase A.P w.g + j =
      w.gb + j - CutSound.PagesQ9.gBase A.P w.g := by omega
  rw [e] at h1 h2
  unfold GX at h1 h2
  rw [hcx] at h1 h2
  rw [(PagesL4.shortF_gq p.q p.R p.M _ _).1] at h1
  rw [(PagesL4.shortF_gq p.q p.R p.M _ _).2] at h2
  rw [C.pq,← C.hPR] at h1 h2
  have ej : A.plan.Wb0 + w.gb + 4 + j = CutSound.PagesQ9.J A.P (w.gb+j) := by
    unfold CutSound.PagesQ9.J
    rw [C.hJ0]
    omega
  rw [ej] at h1 h2
  exact ⟨h1,h2⟩

theorem covered_node (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hf : First A p o) (hl : CutSound.BridgeP.LanesOKP p (p.outs o) d)
    (hs : Slots A p) (hc : Covered (metaRows A n)) (hok : Run A n 0 (jobs (metaRows A n)).length)
    {x ν : ℕ} (hx : x < A.tab.nc) (hν : ν ≤ A.P.N) :
    NodeOK q A.P p.M A.tl A.th (A.tab.res.getD x 0) ν (CutSound.PagesQ9.gOf A.P ν) := by
  obtain ⟨hlo,hhi,hg⟩ := grp_rng C hν
  generalize CutSound.PagesQ9.gOf A.P ν = g at hlo hhi hg ⊢
  have he : 2^3 ≤ (2:ℕ)^A.plan.h := Nat.pow_le_pow_right (by decide) C.ph3
  have hh : 0 < stride A := by unfold stride; omega
  have hz : (ν-A.P.st*g) / stride A < chunks A g := by
    by_contra! hn
    have ht := Nat.mul_le_mul_left (stride A) hn
    have hu := Nat.mul_div_le (ν-A.P.st*g) (stride A)
    have hv := chunks_cover A hh g
    omega
  have h1 := Nat.div_add_mod (ν-A.P.st*g) (stride A)
  have h2 := Nat.mod_lt (ν-A.P.st*g) hh
  obtain ⟨w,hw,hxw,hwg,hwgb,hwnn⟩ := cover_of hc x hx g hg _ hz
  change w.gb = A.P.st*g + stride A * ((ν-A.P.st*g) / stride A) at hwgb
  change w.nn = min (stride A) (min (A.P.st * (g+1)) (A.P.N+1) -
    (A.P.st*g + stride A * ((ν-A.P.st*g) / stride A))) at hwnn
  have hgb : CutSound.PagesQ9.gBase A.P w.g ≤ w.gb := by
    rw [hwg,hwgb]
    exact le_trans (gBase_le C hg) (Nat.le_add_right _ _)
  have hj : ν - w.gb < w.nn := by omega
  have h := node_at C hr hf hl hs hw (all_jobs hok w hw) hgb hxw (ν-w.gb) hj
  rw [show w.gb + (ν-w.gb) = ν by omega,hwg] at h
  exact h

theorem sound (A : Input) (n : ℕ) (C : NdCtx q p A.tab A.plan A.P Kc KA)
    (hr : Recs A p o) (hf : First A p o) (hok : Run A n 0 (jobs (metaRows A n)).length)
    (hs : Slots A p) (hc : Covered (metaRows A n))
    (o1 : PrimeAP.PagesQ9.O1 X A.P) (o2 : PrimeAP.PagesIfaceQ.O2q q A.P D A.tl A.th) :
    PrimeAP.BridgeP.NodeSoundP X p o D := by
  intro _ d hl
  have h3 : CutSound.PagesIfaceQ.O3box q A.P p.M A.tl A.th := by
    intro a ha hcop i hi
    obtain ⟨x,hx,hxa⟩ := C.ress a ha hcop
    have h0 := covered_node C hr hf hl hs hc hok hx (ν := i) (by omega)
    have h1 := covered_node C hr hf hl hs hc hok hx (ν := i+1) (by omega)
    rw [hxa] at h0 h1
    exact ⟨h0.1,h1.2⟩
  have h := PrimeAP.PagesIfaceQ.cellsOK_planQ q A.P p.M D A.tl A.th o1 o2 h3
  rw [C.hPR,← C.pq] at h
  exact h

end PrimeAP.NodePack
end
end
