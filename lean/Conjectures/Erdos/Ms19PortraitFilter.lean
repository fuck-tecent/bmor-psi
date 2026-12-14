import Conjectures.Erdos.Ms19ReturnResolution

namespace MSBounds
open ReturnCode Primrec Filter

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem bounded_any {H : α → β → Prop} {l : α → List β} (hl : Primrec l)
    (h : Scan fun q : α × β => H q.1 q.2) : Scan fun x => ∃ b ∈ l x, H x b := by
  obtain ⟨R,hR,h1,h2⟩ := h
  refine ⟨fun x k => ∃ b ∈ l x, R (x,b) k,?_,?_,?_⟩
  · have hu : PrimrecRel fun b (v:α × ℕ) => R (v.1,b) v.2 :=
      hR.comp (pair (fst.comp snd) fst) (snd.comp snd)
    exact hu.exists_mem_list.comp (hl.comp fst) Primrec.id
  · rintro x k ⟨b,hb,he⟩
    exact ⟨b,hb,h1 _ _ he⟩
  · rintro x ⟨b,hb,he⟩
    exact (h2 (x,b) he).mono fun k hk => ⟨b,hb,hk⟩

theorem scan_map {P : β → Prop} {f : α → β} (hp : Scan P) (hf : Primrec f) :
    Scan fun x => P (f x) := by
  obtain ⟨R,hR,h1,h2⟩ := hp
  exact ⟨fun x n => R (f x) n,hR.comp (hf.comp fst) snd,fun _ => h1 _,fun _ => h2 _⟩

theorem degree_prim {p : α → W} {d : α → ℕ} (hp : Primrec p) (hd : Primrec d) :
    PrimrecPred fun x => (poly (p x)).natDegree ≤ d x := by
  have h : PrimrecPred fun x => ∀ j ∈ List.range ((p x).length+1),
      d x < j → diff ((p x).getD j (0,0)) = 0 := by
    apply allprim (list_range.comp (succ.comp (list_length.comp hp)))
    exact prim_imp (nat_lt.comp (hd.comp fst) snd)
      (Primrec.eq.comp (diff_prim.comp ((list_getD (0,0)).comp (hp.comp fst) snd)) (const 0))
  apply h.of_eq
  intro x
  rw [poly,Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int,
    Polynomial.natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h' j hj
    by_cases he : j < (p x).length + 1
    · rw [ReturnCode.coeff]
      exact h' j (List.mem_range.mpr he) hj
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt ((degree_le _).trans_lt (by omega))
  · intro h' j _ hj
    rw [← ReturnCode.coeff]; exact h' j hj

end MSBounds

namespace MSBounds
open ReturnCode Primrec

noncomputable def path (c z : ℂ) (j : ℕ) : ℂ := (fun w : ℂ => w^2+c)^[j] z
def testDiff (r : Row) (j k : ℕ) : Form :=
  let c := readA r varT
  let z := readB r varT
  vsub (orbit c z j) (orbit c z k)

theorem ev_diff (r : Row) (j k : ℕ) (x : Pt) :
    ev x (testDiff r j k) = 0 ↔
      path (pointA r (x 2)) (pointB r (x 2)) j =
      path (pointA r (x 2)) (pointB r (x 2)) k := by
  simp only [testDiff,ev_sub,ev_orbit,ev_readA,ev_readB,ev_T,path,sub_eq_zero]

def Clear (r : Row) (N : ℕ) :=
  ∀ j ∈ List.range N, ∀ k ∈ List.range N, j = k ∨
    Weak (uni (base r) varT) (testDiff r j k) vone

def Repeats (r : Row) (N : ℕ) :=
  ∃ j ∈ List.range N, ∃ k ∈ List.range N, j ≠ k ∧
    Weak (uni (base r) varT) vzero (testDiff r j k)

theorem clear_inj {r : Row} {N : ℕ} (h : Clear r N) {t : ℂ} (ht : hit (base r) t = 0) :
    Set.InjOn (path (pointA r t) (pointB r t)) (Set.Iio N) := by
  intro j hj k hk e
  rcases h j (List.mem_range.mpr hj) k (List.mem_range.mpr hk) with h'|h'
  · exact h'
  · have h1 : ev ![0,0,t] (uni (base r) varT) = 0 := by
      rw [ev_uni,ev_T]; exact ht
    have h2 := h' _ h1 ((ev_diff r j k ![0,0,t]).mpr e)
    rw [ev_one] at h2
    exact False.elim (one_ne_zero h2)

theorem repeat_not_inj {r : Row} {N : ℕ} (h : Repeats r N) {t : ℂ}
    (ht : hit (base r) t = 0) : ¬ Set.InjOn (path (pointA r t) (pointB r t)) (Set.Iio N) := by
  intro hinj
  obtain ⟨j,hj,k,hk,hne,h⟩ := h
  have h1 : ev ![0,0,t] (uni (base r) varT) = 0 := by
    rw [ev_uni,ev_T]; exact ht
  have h2 := h _ h1 (ev_zero _)
  exact hne (hinj (List.mem_range.mp hj) (List.mem_range.mp hk)
    ((ev_diff r j k ![0,0,t]).mp h2))

theorem repeat_of_not_clear {r : Row} {N : ℕ} (hg : good (base r)) (h : ¬ Clear r N) :
    Repeats r N := by
  simp only [Clear,Weak,ev_uni,ev_T,ev_one] at h
  push Not at h
  obtain ⟨j,hj,k,hk,hne,x,hx,hcol,_⟩ := h
  refine ⟨j,hj,k,hk,hne,?_⟩
  intro y hy _
  rw [ev_uni,ev_T] at hy
  have hx' : ev ![0,0,x 2] (testDiff r j k) = 0 :=
    (ev_diff _ _ _ _).mpr ((ev_diff _ _ _ x).mp hcol)
  have e := transfer_zero hg hx hy _ hx'
  exact (ev_diff r j k y).mpr ((ev_diff r j k ![0,0,y 2]).mp e)

variable {α : Type} [Primcodable α]

theorem pr_diff {r : α → Row} {j k : α → ℕ} (hr : Primrec r) (hj : Primrec j)
    (hk : Primrec k) : Primrec fun x => testDiff (r x) (j x) (k x) := by
  have a := readA_prim.comp hr (const varT)
  have b := readB_prim.comp hr (const varT)
  exact vsub_prim.comp (pr_orbit a b hj) (pr_orbit a b hk)

theorem clear_scan {r : α → Row} {N : α → ℕ} (hr : Primrec r) (hN : Primrec N) :
    Scan fun x => Clear (r x) (N x) := by
  unfold Clear
  apply Scan.all (list_range.comp hN)
  apply Scan.all (list_range.comp (hN.comp fst))
  apply Scan.or (Scan.ofPrim (Primrec.eq.comp (snd.comp fst) snd))
  have hu : Primrec fun p : (α × ℕ) × ℕ => r p.1.1 := hr.comp (fst.comp fst)
  exact weak_scan (uni_prim.comp (base_prim.comp hu) (const varT))
    (pr_diff hu (snd.comp fst) snd) (const vone)

theorem repeats_scan {r : α → Row} {N : α → ℕ} (hr : Primrec r) (hN : Primrec N) :
    Scan fun x => Repeats (r x) (N x) := by
  unfold Repeats
  apply bounded_any (list_range.comp hN)
  apply bounded_any (list_range.comp (hN.comp fst))
  apply Scan.and (Scan.ofPrim (Primrec.eq.comp (snd.comp fst) snd).not)
  have hu : Primrec fun p : (α × ℕ) × ℕ => r p.1.1 := hr.comp (fst.comp fst)
  exact weak_scan (uni_prim.comp (base_prim.comp hu) (const varT))
    (const vzero) (pr_diff hu (snd.comp fst) snd)

end MSBounds

namespace MSBounds
open ReturnCode Primrec

abbrev Job := Query × ℕ
abbrev Parts := List Row × List Row

def limit (i : Job) := i.1.2.1 + i.1.2.2
def Keep (i : Job) (r : Row) : Prop :=
  (poly (base r)).natDegree ≤ i.2 ∧ Clear r (limit i)
def Drop (i : Job) (r : Row) : Prop :=
  ¬ (poly (base r)).natDegree ≤ i.2 ∨ Repeats r (limit i)
def Splits (i : Job) (u : Parts) : Prop :=
  (Invalid i.1 ∨ Answer i.1 (u.1 ++ u.2)) ∧
  (∀ r ∈ u.1, Keep i r) ∧ (∀ r ∈ u.2, Drop i r)

theorem limit_prim : Primrec limit :=
  nat_add.comp (fst.comp (snd.comp fst)) (snd.comp (snd.comp fst))

theorem split_scan : Scan fun p : Job × Parts => Splits p.1 p.2 := by
  apply Scan.and
  · exact scan_map answer_scan (pair (fst.comp fst)
      (list_append.comp (fst.comp snd) (snd.comp snd)))
  apply Scan.and
  · apply Scan.all (fst.comp snd)
    exact (Scan.ofPrim (degree_prim (base_prim.comp snd) (snd.comp (fst.comp fst)))).and
      (clear_scan snd (limit_prim.comp (fst.comp fst)))
  · apply Scan.all (snd.comp snd)
    exact (Scan.ofPrim (degree_prim (base_prim.comp snd) (snd.comp (fst.comp fst))).not).or
      (repeats_scan snd (limit_prim.comp (fst.comp fst)))

theorem splitting (i : Job) : ∃ u, Splits i u := by
  classical
  obtain ⟨l,hi|hl⟩ := answer_exists i.1
  · exact ⟨([],[]),.inl hi,by simp⟩
  let p (r : Row) := decide (Keep i r)
  let u : Parts := (l.filter p,l.filter fun r => !p r)
  have hm (r : Row) : r ∈ u.1 ++ u.2 ↔ r ∈ l := (List.filter_append_perm p l).mem_iff
  refine ⟨u,.inr ⟨fun r hr => hl.1 r ((hm r).mp hr),?_⟩,?_,?_⟩
  · intro c z h
    obtain ⟨r,hr,he⟩ := hl.2 c z h
    exact ⟨r,(hm r).mpr hr,he⟩
  · intro r hr
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  · intro r hr
    change r ∈ l.filter (fun r => !p r) at hr
    obtain ⟨hr,hp⟩ := List.mem_filter.mp hr
    have h : ¬ Keep i r := by simpa [p] using hp
    by_cases hd : (poly (base r)).natDegree ≤ i.2
    · exact .inr (repeat_of_not_clear (hl.1 r hr).1 fun e => h ⟨hd,e⟩)
    · exact .inl hd

def Exact (i : Job) (c z : ℂ) := Sol i.1 c z ∧
  Module.finrank ℚ (IntermediateField.adjoin ℚ ({c,z} : Set ℂ)) ≤ i.2 ∧
  Set.InjOn (path c z) (Set.Iio (limit i))

theorem split_exact {i : Job} {u : Parts} (hu : Splits i u) (hv : ¬ Invalid i.1)
    (c z : ℂ) :
    (∃ a ∈ u.1.map output, Decodes a c z) ↔ Exact i c z := by
  obtain ⟨hs,hc⟩ := hu.1.resolve_left hv
  constructor
  · rintro ⟨a,ha,hd⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,rfl,rfl⟩ := (decodes_out r c z).mp hd
    have h := hs r (List.mem_append.mpr (.inl hr))
    obtain ⟨hdeg,hclear⟩ := hu.2.1 r hr
    exact ⟨(h.2 t ht).1,(degree_exact h ht).trans_le hdeg,clear_inj hclear ht⟩
  · rintro ⟨hsol,hdeg,hinj⟩
    obtain ⟨r,hr,hrep⟩ := hc c z hsol
    have h := hs r hr
    rcases List.mem_append.mp hr with h₁|h₂
    · exact ⟨output r,List.mem_map.mpr ⟨r,h₁,rfl⟩,(decodes_out r c z).mpr
        ⟨codeAt (param r) c z,hrep⟩⟩
    exfalso
    let t := codeAt (param r) c z
    have ht : hit (base r) t = 0 := hrep.1
    have e1 : c = pointA r t := hrep.2.1
    have e2 : z = pointB r t := hrep.2.2
    rw [e1,e2] at hdeg hinj
    rcases hu.2.2 r h₂ with hbad | hrep'
    · exact hbad ((degree_exact h ht).symm.trans_le hdeg)
    · exact repeat_not_inj hrep' ht hinj

end MSBounds

namespace MSBounds
open ReturnCode Primrec

abbrev Request := List ℤ × ℕ × ℕ × ℕ
def arrange (x : Request) : Job := ((input x.1,x.2.2),x.2.1)

theorem arrange_prim : Primrec arrange :=
  pair (pair (input_prim.comp fst) (snd.comp snd)) (fst.comp snd)

theorem keep_prime {i : Job} {u : Parts} (hu : Splits i u) (hv : ¬ Invalid i.1)
    {a : Payload} (ha : a ∈ u.1.map output) : Irreducible (fromList a.1) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  have h := (hu.1.resolve_left hv).1 r (List.mem_append.mpr (.inl hr))
  change Irreducible (fromList ((base r).map diff))
  rw [fromList_output]
  exact good_irred h.1

end MSBounds

open ReturnCode MSBounds in
theorem Conjectures.Erdos.Ms19PortraitFilter : (
by
  classical
  exact
    let P := fun l : List ℤ => l.foldr (fun a p => Polynomial.C (a : ℚ) + Polynomial.X * p) (0 : Polynomial ℚ)
    let dec := fun (r : (List ℤ × List ℤ × List ℤ × ℕ)) (c z : ℂ) =>
      ∃ t : ℂ, Polynomial.aeval t (P r.1) = 0 ∧
        c = Polynomial.aeval t (P r.2.1) / ((r.2.2.2 : ℂ)+1) ∧
        z = Polynomial.aeval t (P r.2.2.1) / ((r.2.2.2 : ℂ)+1)
    let small := fun (D : ℕ) (c z : ℂ) =>
      let E := IntermediateField.adjoin ℚ ({c,z} : Set ℂ)
      FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ D
    let exactOrbit := fun (c z : ℂ) (m n : ℕ) =>
      let a := fun i : ℕ => (fun w : ℂ => w^2+c)^[i] z
      a (m+n) = a m ∧ Set.InjOn a (Set.Iio (m+n))
    ∃ F : List ℤ × ℕ × ℕ × ℕ → List (List ℤ × List ℤ × List ℤ × ℕ), Computable F ∧
    ∀ l : List ℤ, P l ≠ 0 → ∀ D m n : ℕ, 1 ≤ D → 1 ≤ n →
    let S := F (l,D,m,n)
    (∀ r ∈ S, Irreducible (P r.1)) ∧
    ∀ c z : ℂ, ((∃ r ∈ S, dec r c z) ↔
      Polynomial.aeval c (P l) = 0 ∧ small D c z ∧ exactOrbit c z m n)
) := by
  classical
  obtain ⟨f,hf,h⟩ := Scan.select (H:=Splits) split_scan splitting
  refine ⟨fun x => (f (arrange x)).1.map output,
    send_prim.to_comp.comp (Primrec.fst.to_comp.comp (hf.comp arrange_prim.to_comp)),?_⟩
  intro l hl D m n _ hn
  let i := arrange (l,D,m,n)
  have he : fromList l = poly i.1.1 := fromList_input l
  have hv : ¬ Invalid i.1 := by
    rintro (hz|hz)
    · apply hl
      change fromList l = 0
      rw [he,poly,hz,Polynomial.map_zero]
    · exact (Nat.ne_of_gt hn) hz
  refine ⟨fun _ ha => keep_prime (h i) hv ha,?_⟩
  intro c z
  change (∃ a ∈ (f i).1.map output, Decodes a c z) ↔ Polynomial.aeval c (fromList l) = 0 ∧ _
  rw [split_exact (h i) hv,he]
  constructor
  · rintro ⟨hs,hdeg,hinj⟩
    obtain ⟨hc,hz⟩ := integral_sol hv hs
    exact ⟨hs.1,⟨IntermediateField.finiteDimensional_adjoin_pair hc hz,hdeg⟩,
      sub_eq_zero.mp hs.2,hinj⟩
  · rintro ⟨hp,⟨_,hdeg⟩,hret,hinj⟩
    exact ⟨⟨hp,sub_eq_zero.mpr hret⟩,hdeg,hinj⟩
