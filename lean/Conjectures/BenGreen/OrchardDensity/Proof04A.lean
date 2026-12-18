import Conjectures.BenGreen.OrchardDensity.Proof03D

noncomputable section
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Belongs (A : Finset P) (L : Latin) :=
  ∀ ⦃p q r : P⦄, (p,q,r) ∈ L.T → p ∈ A ∧ q ∈ A ∧ r ∈ A
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Curves := Fin 8 → Curve
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def sign (F : Curves) (a : Diagram) (i : Fin 8) : Mark ℝ :=
  mark (F i) (a.point i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Drawn (F : Curves) (a : Diagram) :=
  Face (sign F a 0) (sign F a 1) (sign F a 2) (sign F a 3)
    (sign F a 4) (sign F a 5) (sign F a 6) (sign F a 7)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Sound (F : Curves) (a : Diagram) :=
  balanced (sign F a 0) (sign F a 1) (sign F a 2) (sign F a 3)
    (sign F a 4) (sign F a 5) (sign F a 6) (sign F a 7)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Signed (F : Curves) (a : Diagram) := ∀ i, meets (F i) (sign F a i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reading (F : Curves) (a : Diagram) : Rim :=
  ⟨sign F a 0,sign F a 2,sign F a 6,sign F a 7⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tipOf (F : Curves) (a : Diagram) : Tip :=
  let s := sign F a
  ⟨s 0,s 1,s 2,s 3,s 4,step (s 0) (s 3) (s 6) * step (s 6) (s 5) (s 7),step (s 2) (s 4) (s 7)⟩
variable {A : Finset P} {n k K : ℕ} {L : Latin} {a c : Diagram} {S : Finset Diagram}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.common (u : Fits L a) (v : Fits L c) (e : a.outer = c.outer) :
    a.q = c.q ∧ a.d = c.d ∧ a.b = c.b ∧ a.h = c.h := by
  simp only [Diagram.outer,Prod.mk.injEq] at e
  obtain ⟨x,i,j,t⟩ := e
  exact ⟨L.xz _ _ _ _ (x ▸ i ▸ u.far₀) v.far₀, L.xz _ _ _ _ (x ▸ j ▸ u.far₁) v.far₁,
    L.xz _ _ _ _ (t ▸ i ▸ u.far₂) v.far₂, L.xz _ _ _ _ (t ▸ j ▸ u.far₃) v.far₃⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.same_far (u : Fits L a) (v : Fits L c) (e : a.key = c.key) :
    a.w = c.w ∧ a.z = c.z ∧ a.h = c.h := by
  simp only [Diagram.key,Prod.mk.injEq] at e
  obtain ⟨w,z,x⟩ := e
  exact ⟨w,z,L.xz _ _ _ _ (z ▸ w ▸ u.near₃) v.near₃⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_rim {F : Curves} (u : Fits L a) (v : Fits L c) (e : a.outer = c.outer)
    (o : Signed F a) (f : Drawn F a) (bad : ¬Sound F a) :
    reading F a ∈ failures (F 0) (F 2) (F 6) (F 7)
      (sign F c 1) (sign F c 3) (sign F c 4) (sign F c 5) := by
  obtain ⟨q,d,b,h⟩ := u.common v e
  have q' : sign F c 1 = sign F a 1 := congrArg (mark (F 1)) q.symm
  have d' : sign F c 3 = sign F a 3 := congrArg (mark (F 3)) d.symm
  have b' : sign F c 4 = sign F a 4 := congrArg (mark (F 4)) b.symm
  have h' : sign F c 5 = sign F a 5 := congrArg (mark (F 5)) h.symm
  rw [q',d',b',h']
  exact ⟨f,o 0,o 2,o 6,o 7,bad⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma good_tip {F : Curves} (u : Fits L a) (v : Fits L c) (e : a.key = c.key)
    (o : Signed F a) (f : Drawn F a) (t : Sound F a) :
    tipOf F a ∈ tips (F 0) (F 1) (F 2) (F 3) (F 4) (sign F c 6) (sign F c 7)
      (step (sign F c 6) (sign F c 5) (sign F c 7)) 1 := by
  obtain ⟨w,z,h⟩ := u.same_far v e
  have w' : sign F c 6 = sign F a 6 := congrArg (mark (F 6)) w.symm
  have z' : sign F c 7 = sign F a 7 := congrArg (mark (F 7)) z.symm
  have h' : sign F c 5 = sign F a 5 := congrArg (mark (F 5)) h.symm
  rw [w',z',h']
  exact ⟨Face.tip f t,o 0,o 1,o 2,o 3,o 4⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma key_size (inA : Belongs A L) (le : A.card ≤ n) (g : ∀ a ∈ S, Fits L a) :
    (S.image Diagram.key).card ≤ n^3 := by
  have sub : S.image Diagram.key ⊆ A ×ˢ (A ×ˢ A) := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have u := g a ha
    exact mem_product.mpr ⟨(inA u.near₁).2.2,mem_product.mpr ⟨(inA u.near₂).1,(inA u.far₀).1⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_product,show n^3 = n*(n*n) by ring]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le le)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma outer_size (inA : Belongs A L) (le : A.card ≤ n) (g : ∀ a ∈ S, Fits L a) :
    (S.image Diagram.outer).card ≤ n^4 := by
  have sub : S.image Diagram.outer ⊆ A ×ˢ (A ×ˢ (A ×ˢ A)) := by
    intro _ h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    have u := g a ha
    exact mem_product.mpr ⟨(inA u.far₀).1,mem_product.mpr ⟨(inA u.far₀).2.2,
      mem_product.mpr ⟨(inA u.far₁).2.2,(inA u.far₂).1⟩⟩⟩
  refine (card_le_card sub).trans ?_
  rw [card_product,card_product,card_product,show n^4 = n*(n*(n*n)) by ring]
  exact Nat.mul_le_mul le (Nat.mul_le_mul le (Nat.mul_le_mul le le))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_bad (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k : ℕ} {F : Curves}
    {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) →
    (∀ a ∈ S, ¬Sound F a) → S.card ≤ n^4 * (m*k) := by
  obtain ⟨m,lim⟩ := few_failures D
  refine ⟨m,?_⟩
  intro L A n k F S inA le cap size g ok f bad
  apply count_groups Diagram.outer _ _ (outer_size inA le g)
  intro c hc T ts same
  obtain ⟨B,bl,h⟩ := lim (F 0) (F 2) (F 6) (F 7) (size 0) (size 2) (size 6) (size 7)
    (sign F c 1) (sign F c 3) (sign F c 4) (sign F c 5)
  have e (a) (ha : a ∈ T) : a.p.1 ∈ B :=
    h _ (bad_rim (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (bad _ (ts ha)))
  refine (group_bound (fun a => a.p.1) B (c := k) e ?_).trans (Nat.mul_le_mul_right _ bl)
  intro x _ U ut fixed
  refine (card_le_card_of_injOn Diagram.p (t := A.filter fun p => p.1 = x) ?_ ?_).trans
    (Spatial.vertical_bound cap _)
  · exact fun _ ha => mem_filter.mpr ⟨(inA (g _ (ts (ut ha))).near₀).1,fixed _ ha⟩
  intro a ha b hb eq
  exact (g _ (ts (ut ha))).by_outer (g _ (ts (ut hb)))
    ((same _ (ut ha)).trans (same _ (ut hb)).symm) eq
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Regular (F : Curve) (p : P) := value F p = 0 ∧ (mark F p).2 ≠ 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def badSlope (p q : Mark ℝ) := p.1.1 = q.1.1 ∨ pitch p p q = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma oblique {p q r : Mark ℝ} (h : area p q r = 0)
    (a : ¬badSlope p q) (b : ¬badSlope q r) (c : ¬badSlope r p) : Join p q r := by
  obtain ⟨pq,l⟩ := not_or.mp a
  obtain ⟨qr,m⟩ := not_or.mp b
  obtain ⟨rp,n⟩ := not_or.mp c
  let u := (p.1.2-q.1.2)/(p.1.1-q.1.1)
  let v := q.1.2-u*q.1.1
  have cp : cut u v p := by
    unfold cut v u
    have := sub_ne_zero.mpr pq
    field_simp
    ring
  have cq : cut u v q := by unfold cut v; ring
  have cr : cut u v r := by
    unfold cut v u
    have := sub_ne_zero.mpr pq
    unfold area at h
    field_simp
    linear_combination h
  refine ⟨h,pq,Ne.symm rp,qr,?_,?_,?_⟩
  · rw [pitch_eq _ cq cr]
    exact mul_ne_zero (normal_ne l cp cq) (sub_ne_zero.mpr (Ne.symm qr))
  · rw [pitch_eq _ cp cr]
    exact mul_ne_zero (normal_ne m cq cr) (sub_ne_zero.mpr rp)
  rw [pitch_eq _ cq cp]
  exact mul_ne_zero (normal_ne n cr cp) (sub_ne_zero.mpr pq)
variable {A : Finset P} {k : ℕ} {F G : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma tangent_bound (cap : Capped A k) (p : P) (g : Regular F p) :
    (A.filter fun q => pitch (mark F p) (mark F p) (mark G q) = 0).card ≤ k := by
  let n := (mark F p).2
  apply cap _ (filter_subset ..) p (-n.2,n.1)
  intro q h
  have e : n.1*(q.1-p.1)+n.2*(q.2-p.2)=0 := (mem_filter.mp h).2
  by_cases b : n.1 = 0
  · have c : n.2 ≠ 0 := fun z => g.2 (Prod.ext b z)
    rw [b,zero_mul,zero_add] at e
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left c)
    refine ⟨(p.1-q.1)/n.2,Prod.ext ?_ ?_⟩
    · change q.1 = p.1 + (p.1-q.1)/n.2*(-n.2)
      field_simp
      ring
    change q.2 = p.2 + (p.1-q.1)/n.2*n.1
    rw [b,mul_zero,add_zero,eq]
  refine ⟨(q.2-p.2)/n.1,Prod.ext ?_ ?_⟩
  · change q.1 = p.1 + (q.2-p.2)/n.1*(-n.2)
    field_simp
    linear_combination e
  change q.2 = p.2 + (q.2-p.2)/n.1*n.1
  rw [div_mul_cancel₀ _ b]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slope_bound (cap : Capped A k) (p : P) (g : Regular F p) :
    (A.filter fun q => badSlope (mark F p) (mark G q)).card ≤ 2*k := by
  have sub : (A.filter fun q => badSlope (mark F p) (mark G q)) ⊆
      (A.filter fun q => q.1 = p.1) ∪
      (A.filter fun q => pitch (mark F p) (mark F p) (mark G q) = 0) := by
    intro q h
    obtain ⟨m,e⟩ := mem_filter.mp h
    rcases e with a|b
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨m,a.symm⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,b⟩))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (Spatial.vertical_bound cap _) (tangent_bound cap p g)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_pairs {I : Type} {S : Finset I} (cap : Capped A k) (p q : I → P)
    (mem : ∀ a ∈ S, p a ∈ A ∧ q a ∈ A) (reg : ∀ a ∈ S, Regular F (p a))
    (bad : ∀ a ∈ S, badSlope (mark F (p a)) (mark G (q a)))
    (unique : ∀ a ∈ S, ∀ c ∈ S, p a = p c → q a = q c → a = c) :
    S.card ≤ A.card*(2*k) := by
  apply count_groups p
  · exact card_le_card (image_subset_iff.mpr fun _ ha => (mem _ ha).1)
  intro b hb T ts e
  apply (card_le_card_of_injOn q ?_ ?_).trans (slope_bound (G := G) cap _ (reg b hb))
  · intro a ha
    apply mem_filter.mpr
    exact ⟨(mem _ (ts ha)).2,by rw [← e _ ha]; exact bad _ (ts ha)⟩
  intro a ha c hc eq
  exact unique a (ts ha) c (ts hc) ((e _ ha).trans (e _ hc).symm) eq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def proper (F G H : Curve) (t : Triple) :=
  Join (mark F t.1) (mark G t.2.1) (mark H t.2.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def straight (L : Latin) :=
  ∀ ⦃p q r : P⦄, (p,q,r) ∈ L.T → wedge (p-q) (r-q) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_triples {L : Latin} {T : Finset Triple} {H : Curve}
    (cap : Capped A k) (mem : Belongs A L) (col : straight L)
    (sub : T ⊆ L.T) (good : ∀ a ∈ T, Regular F a.1 ∧ Regular G a.2.1 ∧ Regular H a.2.2)
    (bad : ∀ a ∈ T, ¬proper F G H a) : T.card ≤ 6*k*A.card := by
  let N := A.card*(2*k)
  have rt : 6*k*A.card = N+(N+N) := by unfold N;ring
  rw [rt]
  apply two_cases (fun a => badSlope (mark F a.1) (mark G a.2.1))
  · intro S st fail
    refine bad_pairs cap Prod.fst (fun t => t.2.1) ?_ (fun _ ha => (good _ (st ha)).1) fail ?_
    · intro a ha
      have m := mem (sub (st ha))
      exact ⟨m.1,m.2.1⟩
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change p=p' at e
    change q=q' at h
    subst p' q'
    rw [L.xy _ _ _ _ (sub (st ha)) (sub (st hb))]
  intro S st ok
  apply two_cases (fun a => badSlope (mark G a.2.1) (mark H a.2.2))
  · intro U us fail
    refine bad_pairs cap (fun t => t.2.1) (fun t => t.2.2)
      (fun _ h => (mem (sub (st (us h)))).2) (fun _ h => (good _ (st (us h))).2.1) fail ?_
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change q=q' at e
    change r=r' at h
    subst q' r'
    rw [L.yz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]
  intro U us ok'
  refine bad_pairs (F := H) (G := F) cap (fun t => t.2.2) Prod.fst ?_
    (fun _ h => (good _ (st (us h))).2.2) ?_ ?_
  · intro a ha
    have m := mem (sub (st (us ha)))
    exact ⟨m.2.2,m.1⟩
  · intro a ha
    by_contra c
    exact bad a (st (us ha)) (oblique (col (sub (st (us ha)))) (ok a (us ha)) (ok' a ha) c)
  rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
  change r=r' at e
  change p=p' at h
  subst r' p'
  rw [L.xz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p q r a b : Mark L}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma carries_motion (left : Join p q r) (right : Join a b r)
    (hp : Guided K p) (hr : Guided K r) (ha : Guided K a) (H : Derivation K L L)
    (hq : Rest H q) (hb : Rest H b) (move : H p.1.1 ≠ 0) : a.2.2 = 0 ∨ H a.1.1 ≠ 0 := by
  obtain ⟨s,hs⟩ := hp.speed left H
  obtain ⟨t,ht⟩ := hr.speed left.flip H
  obtain ⟨u,hu⟩ := ha.speed right H
  have ns : s ≠ 0 := fun e => move (by rw [hs.fst,e,mul_zero])
  have e : pitch p q r * s = pitch r q p * t := left.speeds hs hq ht
  have nt : t ≠ 0 := fun z => mul_ne_zero left.left ns (e.trans (by rw [z,mul_zero]))
  have j : pitch a b r * u = pitch r b a * t := right.speeds hu hb ht
  have nu : u ≠ 0 := fun z => mul_ne_zero right.right nt (j.symm.trans (by rw [z,mul_zero]))
  by_cases nz : a.2.2 = 0
  · exact .inl nz
  exact .inr (by rw [hu.fst];exact mul_ne_zero (neg_ne_zero.mpr nz) nu)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma dependent (left : Join p q r) (right : Join a b r)
    (hp : Guided K p) (hr : Guided K r) (ha : Guided K a)
    (hq : ∀ H : Derivation K L L, Quiet H q) (hb : ∀ H : Derivation K L L, Quiet H b) :
    ¬ AssignPair K p.1.1 a.1.1 := by
  intro z
  obtain ⟨H,u,v⟩ := z 1 0
  obtain ⟨J,_,w⟩ := z 0 1
  have e := (carries_motion left right hp hr ha H (hq H).1 (hb H).1
    (by rw [u];exact one_ne_zero)).resolve_right (not_not.mpr v)
  obtain ⟨s,h⟩ := ha.speed right J
  exact one_ne_zero (w.symm.trans (by rw [h.fst,e,neg_zero,zero_mul]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def jointSet (F G : Curve) (q b : Mark ℝ) : Set (Mark ℝ × Mark ℝ × Mark ℝ) :=
  {x | Join x.1 q x.2.2 ∧ Join x.2.1 b x.2.2 ∧
    meets F x.1 ∧ meets F x.2.1 ∧ meets G x.2.2}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem joint_equation (d : ℕ) : ∃ m : ℕ, ∀ F G : Curve,
    F.totalDegree ≤ d → G.totalDegree ≤ d → ∀ q b : Mark ℝ,
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ m ∧
      ∀ a ∈ jointSet F G q b, value f (a.1.1.1,a.2.1.1.1) = 0 := by
  by_contra! h
  choose F G df dg q b no using h
  obtain ⟨x,hx,ind⟩ := generic (fun n => jointSet (F n) (G n) (q n) (b n))
    (fun a => atPt (a.1.1.1,a.2.1.1.1)) no
  apply dependent (across_join (p := fun s => (x s).1) (q := q ∘ cost)
    (r := fun s => (x s).2.2) fun s => (hx s).1)
    (across_join (p := fun s => (x s).2.1) (q := b ∘ cost) (r := fun s => (x s).2.2)
      fun s => (hx s).2.1)
    (guide F df fun s => (hx s).2.2.1) (guide G dg fun s => (hx s).2.2.2.2)
    (guide F df fun s => (hx s).2.2.2.1) (quiet_const q) (quiet_const b)
  intro v w
  obtain ⟨H,hH⟩ := assign ind ![v,w]
  exact ⟨H,hH 0,hH 1⟩
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
variable {k m d D n : ℕ} {L : Latin} {A B : Finset P} {w : P × P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def abscissae (x : P × P) : P := (x.1.1,x.2.1)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def tracePairs (A B : Finset P) := (A ×ˢ A).filter fun x => abscissae x ∈ B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma trace_le (cap : Capped A k) (B : Finset P) :
    (tracePairs A B).card ≤ B.card * k^2 := by
  refine group_bound abscissae B (fun _ h => (mem_filter.mp h).2) ?_
  intro p _ S sub same
  let V (x : ℝ) := A.filter fun u => u.1 = x
  have ub : S ⊆ V p.1 ×ˢ V p.2 := by
    intro a ha
    obtain ⟨i,j⟩ := mem_product.mp (mem_filter.mp (sub ha)).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨i,(show (abscissae a).1 = p.1 from congrArg Prod.fst (same a ha))⟩,
      mem_filter.mpr ⟨j,(show (abscissae a).2 = p.2 from congrArg Prod.snd (same a ha))⟩⟩
  apply (card_le_card ub).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (Spatial.vertical_bound cap _) (Spatial.vertical_bound cap _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def selected (L : Latin) (w : P × P) (B : Finset P) :=
  (sources L w).filter fun x => abscissae x ∈ B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma source_inside (rows : L.A ⊆ A) :
    sources L w ⊆ A ×ˢ A :=
  (filter_subset ..).trans (product_subset_product rows rows)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma selected_inside (rows : L.A ⊆ A) :
    selected L w B ⊆ tracePairs A B :=
  fun _ h => mem_filter.mpr ⟨source_inside rows (mem_filter.mp h).1,(mem_filter.mp h).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Linked (L : Latin) (d : ℕ) :=
  ∀ w : P × P, ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧
    ∀ x ∈ sources L w, value f (abscissae x) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma from_joins (m : ℕ) : ∃ d : ℕ, ∀ {L : Latin} {F G : Curve},
    F.totalDegree ≤ m → G.totalDegree ≤ m →
    (∀ t ∈ L.T, value F t.1 = 0 ∧ value G t.2.2 = 0 ∧ proper F (X 0) G t) →
    Linked L d := by
  obtain ⟨d,h⟩ := joint_equation m
  refine ⟨d,?_⟩
  intro L F G df dg good w
  obtain ⟨f,nf,ef,e⟩ := h F G df dg (mark (X 0) w.1) (mark (X 0) w.2)
  refine ⟨f,nf,ef,?_⟩
  intro a ha
  obtain ⟨r,_,p,q⟩ := (mem_filter.mp ha).2
  obtain ⟨u,j,k⟩ := good _ p
  obtain ⟨v,_,l⟩ := good _ q
  exact e (mark F a.1,mark F a.2,mark G r)
    ⟨k,l,⟨u,rfl⟩,⟨v,rfl⟩,⟨j,rfl⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pick_section (rows : L.A ⊆ A) (linked : Linked L d)
    (h : (sources L w).Nonempty) : ∃ B : Finset P, Section (A.image Prod.fst) d B ∧
      (sources L w).card ≤ d * (selected L w B).card := by
  obtain ⟨f,nf,df,s⟩ := linked w
  obtain ⟨C,ec,good,covers⟩ := Erdos101SecantComponents.component_cover nf
  let B := sectionPts (A.image Prod.fst)
  let E := fun g => selected L w (B g)
  have covered : sources L w ⊆ C.biUnion E := by
    intro x hx
    obtain ⟨g,hg,hv⟩ := covers (WithLp.toLp 2 (atPt (abscissae x))) (s x hx)
    obtain ⟨a,b⟩ := mem_product.mp (source_inside rows hx)
    exact mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨hx,mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image.mpr ⟨_,a,rfl⟩,mem_image.mpr ⟨_,b,rfl⟩⟩,hv⟩⟩⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨i,hi,_⟩ := mem_biUnion.mp (covered hx)
  obtain ⟨g,hg,top⟩ := C.exists_max_image (fun g => (E g).card) ⟨i,hi⟩
  refine ⟨B g,⟨g,(good g hg).1,(good g hg).2.trans df,rfl⟩,?_⟩
  refine (card_le_card covered).trans <| card_biUnion_le.trans <| (sum_le_sum top).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (ec.trans df)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma rich_picks (rows : L.A ⊆ A) (linked : Linked L d)
    (cap : Capped A k) (np : 0 < n) (h : w ∈ largePairs L n D) :
    ∃ B : Finset P, Section (A.image Prod.fst) d B ∧
      n ≤ (D*d*k^2) * B.card ∧ (sources L w).card ≤ d * (selected L w B).card := by
  have le := (mem_filter.mp h).2
  obtain ⟨B,s,b⟩ := pick_section (w := w) rows linked (card_pos.mp (Nat.pos_of_mul_pos_left
    (np.trans_le le)))
  refine ⟨B,s,?_,b⟩
  have c := (card_le_card (selected_inside (w := w) (B := B) rows)).trans (trace_le cap B)
  exact le.trans ((Nat.mul_le_mul_left D (b.trans (Nat.mul_le_mul_left _ c))).trans_eq (by ring))
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial LatinTable
open scoped Classical
noncomputable section
variable {L : Latin} {n k d C D R : ℕ} {A : Finset P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def supportCost (k d D : ℕ) := sectionCost d (D*d*k^2) * (d*k^2)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def markedRows (L : Latin) (A : Finset P) (F : Finset (Finset P)) :=
  L.rows ∩ F.biUnion fun B => tracePairs A B ×ˢ tracePairs A B
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma marked_bound (cap : Capped A k) (an : A.card ≤ n)
    (big : blockSize d (D*d*k^2) ≤ n) (F : Finset (Finset P))
    (sec : ∀ B ∈ F, Section (A.image Prod.fst) d B)
    (rich : ∀ B ∈ F, n ≤ (D*d*k^2)*B.card) :
    (markedRows L A F).card ≤ supportCost k d D * n^3 := by
  have le : (A.image Prod.fst).card ≤ n := card_image_le.trans an
  have many := rich_sections F le big sec rich
  refine (card_le_card inter_subset_right).trans <| card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ F, (d*n*k^2)^2 := by
      apply sum_le_sum
      intro B hb
      have size : B.card ≤ d*n := (sec _ hb).cost.trans (Nat.mul_le_mul_left _ le)
      have p := (trace_le cap B).trans (Nat.mul_le_mul_right _ size)
      rw [card_product,sq]
      exact Nat.mul_le_mul p p
    _ = F.card * (d*n*k^2)^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ sectionCost d (D*d*k^2)*n * (d*n*k^2)^2 := Nat.mul_le_mul_right _ many
    _ = supportCost k d D * n^3 := by unfold supportCost; ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma selected_sq (rows : L.A ⊆ A) {F : Finset (Finset P)} {B : Finset P}
    (hb : B ∈ F) (w : P × P) :
    (selected L w B).card^2 ≤ ((markedRows L A F).filter fun q => L.square q w).card := by
  rw [sq,← card_product]
  apply card_le_card
  intro q h
  obtain ⟨g,j⟩ := mem_product.mp h
  obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp g).1
  obtain ⟨c,e⟩ := mem_filter.mp (mem_filter.mp j).1
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨mem_product.mpr ⟨a,c⟩,
    mem_biUnion.mpr ⟨B,hb,mem_product.mpr ⟨selected_inside rows g,selected_inside rows j⟩⟩⟩,b,e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem small_support (cap : Capped A k) (an : A.card ≤ n)
    (rows : L.A ⊆ A) (linked : Linked L d) (D : ℕ)
    (big : blockSize d (D*d*k^2) ≤ n) :
    ∃ W ⊆ L.rows, W.card ≤ supportCost k d D * n^3 ∧
      (∑ w ∈ largePairs L n D, (sources L w).card^2) ≤
        d^2 * ∑ q ∈ W, (L.witnesses q).card := by
  have np : 0 < n := (Nat.succ_pos _).trans_le big
  choose! B hB rich hits using fun w (h : w ∈ largePairs L n D) => rich_picks rows linked cap np h
  let F := (largePairs L n D).image B
  let W := markedRows L A F
  have top : W.card ≤ supportCost k d D * n^3 :=
    marked_bound cap an big F (by
      intro a ha
      obtain ⟨w,h,rfl⟩ := mem_image.mp ha
      exact hB w h) (by
      intro a ha
      obtain ⟨w,h,rfl⟩ := mem_image.mp ha
      exact rich w h)
  refine ⟨W,inter_subset_left,top,?_⟩
  calc
    _ ≤ ∑ w ∈ largePairs L n D, d^2 * (W.filter fun q => L.square q w).card := by
      apply sum_le_sum
      intro w hw
      apply (Nat.pow_le_pow_left (hits w hw) 2).trans
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (selected_sq rows (mem_image_of_mem B hw) w)
    _ = d^2 * ∑ q ∈ W, ((largePairs L n D).filter (L.square q)).card := by
      rw [← mul_sum]
      exact congrArg (d^2 * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun w q => L.square q w))
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum fun _ _ =>
      card_le_card (filter_subset_filter _ (filter_subset ..)))
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial LatinTable
open scoped Classical
noncomputable section
variable {L : Latin} {A : Finset P} {n k C D d R : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma witness_mass (b : L.B.card ≤ n) (np : 0 < n) (W : Finset (Rows P))
    (mass : n^3 ≤ D * ∑ w ∈ largePairs L n D, (sources L w).card)
    (pairs : (∑ w ∈ largePairs L n D, (sources L w).card^2) ≤
      d^2 * ∑ q ∈ W, (L.witnesses q).card) :
    n^4 ≤ (D*d)^2 * ∑ q ∈ W, (L.witnesses q).card := by
  have sz : (largePairs L n D).card ≤ n^2 :=
    (card_filter_le ..).trans (by rw [card_product,sq];exact Nat.mul_le_mul b b)
  apply le_of_mul_le_mul_left _ (pow_pos np 2)
  calc
    _ = (n^3)^2 := by ring
    _ ≤ (D * ∑ w ∈ largePairs L n D, (sources L w).card)^2 := Nat.pow_le_pow_left mass _
    _ = D^2 * (∑ w ∈ largePairs L n D, (sources L w).card)^2 := mul_pow ..
    _ ≤ D^2 * (n^2 * (d^2 * ∑ q ∈ W, (L.witnesses q).card)) :=
      Nat.mul_le_mul_left _ ((cs _ _).trans (Nat.mul_le_mul sz pairs))
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cube_mass (np : 0 < n) {W : Finset (Rows P)} (sub : W ⊆ L.rows)
    (support : W.card ≤ R*n^3) (mass : n^4 ≤ D * ∑ q ∈ W, (L.witnesses q).card) :
    n^5 ≤ D^2 * R * L.cubes.card := by
  have pay : (∑ q ∈ W, (L.witnesses q).card^2) ≤ L.cubes.card := by
    rw [cubes_eq_sum]
    exact sum_le_sum_of_subset sub
  apply le_of_mul_le_mul_left _ (pow_pos np 3)
  calc
    _ = (n^4)^2 := by ring
    _ ≤ (D * ∑ q ∈ W, (L.witnesses q).card)^2 := Nat.pow_le_pow_left mass _
    _ = D^2 * (∑ q ∈ W, (L.witnesses q).card)^2 := mul_pow ..
    _ ≤ D^2 * ((R*n^3)*L.cubes.card) :=
      Nat.mul_le_mul_left _ ((cs _ _).trans (Nat.mul_le_mul support pay))
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem linked_cubes (k d C : ℕ) :
    ∃ R N : ℕ, 0 < R ∧ ∀ {A : Finset P} {L : Latin} {n : ℕ},
      N ≤ n → A.card ≤ n → Capped A k → L.A ⊆ A → L.B.card ≤ n → L.C.card ≤ n →
      Linked L d → n^2 ≤ C * L.T.card → n^5 ≤ R * L.cubes.card := by
  let D := 2*C^2
  refine ⟨((D*d)^2)^2 * supportCost k d D + 1,blockSize d (D*d*k^2),Nat.succ_pos _,?_⟩
  intro A L n big an cap rows b c eqs mass
  have np : 0 < n := (Nat.succ_pos _).trans_le big
  obtain ⟨W,sub,size,pairs⟩ := small_support cap an rows eqs D big
  exact (cube_mass np sub size (witness_mass b np W (large_mass b c np mass) pairs)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _))
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Web
open Motion Finset MvPolynomial
open scoped Classical
noncomputable section
variable {r : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Q := restrictTotalDegree (Fin 2) ℝ 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def conics (Y : Fin r → P) : Submodule ℝ Curve :=
  Q ⊓ ⨅ i, LinearMap.ker (aeval (atPt (Y i)) : Curve →ₐ[ℝ] ℝ).toLinearMap
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma conics_le (Y : Fin r → P) : conics Y ≤ Q := inf_le_left
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
instance finite_conics (Y : Fin r → P) : Module.Finite ℝ (conics Y) :=
  Module.Finite.of_injective (Submodule.inclusion (conics_le Y))
    (Submodule.inclusion_injective _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma mem_conics {F : Curve} {Y : Fin r → P} :
    F ∈ conics Y ↔ F.totalDegree ≤ 2 ∧ ∀ i, value F (Y i) = 0 := by
  simp only [conics,Q,Submodule.mem_inf,mem_restrictTotalDegree,Submodule.mem_iInf,
    LinearMap.mem_ker,AlgHom.toLinearMap_apply,aeval_eq_eval,value]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def restDim (Y : Fin r → P) := Module.finrank ℝ (conics Y)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def dimQ := Module.finrank ℝ Q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def push {α : Type} (v : α) (V : Fin r → α) : Fin (r+1) → α := Fin.cons v V
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_head {α : Type} (v : α) (V : Fin r → α) : push v V 0 = v := rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma push_tail {α : Type} (v : α) (V : Fin r → α) (i : Fin r) : push v V i.succ = V i :=
  Fin.cons_succ ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma test_conic (Y : Fin r → P) :
    ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ 2 ∧ ∀ p, value F p ≠ 0 →
      restDim (push p Y) = 0 ∨ restDim (push p Y) < restDim Y := by
  have sub (p : P) : conics (push p Y) ≤ conics Y := by
    intro G hg
    obtain ⟨gd,h⟩ := mem_conics.mp hg
    exact mem_conics.mpr ⟨gd,fun i => by simpa only [push_tail] using h i.succ⟩
  by_cases e : conics Y = ⊥
  · refine ⟨1,one_ne_zero,by simp,fun p _ => Or.inl (Submodule.finrank_eq_zero.mpr ?_)⟩
    exact bot_unique ((sub _).trans_eq e)
  obtain ⟨F,hf,nf⟩ := (Submodule.ne_bot_iff _).mp e
  refine ⟨F,nf,(mem_conics.mp hf).1,fun p h => Or.inr
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (sub p) ?_))⟩
  intro rev
  exact h ((mem_conics.mp (rev hf)).2 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma conic_zero {Y : Fin r → P} (e : restDim Y = 0) {F : Curve} (d : F.totalDegree ≤ 2)
    (van : ∀ i, value F (Y i) = 0) : F = 0 :=
  (Submodule.finrank_eq_zero.mp e).le (mem_conics.mpr ⟨d,van⟩)
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma count_scaled {I X : Type} [DecidableEq X] {S : Finset I} (f : I → X) (k a c : ℕ)
    (h : (S.image f).card ≤ a)
    (one : ∀ b ∈ S, ∀ U ⊆ S, (∀ i ∈ U, f i = f b) → k*U.card ≤ c) :
    k*S.card ≤ a*c := by
  have m : Set.MapsTo f (↑S) (↑(S.image f)) := fun _ b => mem_image_of_mem f b
  rw [card_eq_sum_card_fiberwise m,mul_sum]
  refine (sum_le_sum (g := fun _ => c) ?_).trans ?_
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact one b hb _ (filter_subset ..) fun _ ha => (mem_filter.mp ha).2
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_good (D : ℕ) : ∃ m : ℕ, ∀ {L : Latin} {A : Finset P} {n k K : ℕ}
    {F : Curves} {S : Finset Diagram}, Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoids A n K 3 →
    (∀ a ∈ S, Sound F a) → K*S.card ≤ n^3 * (K*(m*n*k^2)+m*n^2) := by
  obtain ⟨m,lim⟩ := cover_corners D
  refine ⟨m,?_⟩
  intro L A n k K F S inA le cap size g ok f av good
  apply count_scaled Diagram.key _ _ _ (key_size inA le g)
  intro c hc T ts same
  have h := lim (F 0) (F 1) (F 2) (F 3) (F 4) (size 0) (size 1) (size 2) (size 3) (size 4)
    (sign F c 6) (sign F c 7) (step (sign F c 6) (sign F c 5) (sign F c 7)) 1
  refine h.count cap le av (tipOf F) ?_ ?_ ?_
  · exact fun _ ha => good_tip (g _ (ts ha)) (g _ hc) (same _ ha)
      (ok _ (ts ha)) (f _ (ts ha)) (good _ (ts ha))
  · intro a ha
    have z := inA (g a (ts ha)).near₀
    exact ⟨z.1,z.2.2⟩
  intro a ha b hb e
  exact (g _ (ts ha)).by_key (g _ (ts hb))
    ((same _ ha).trans (same _ hb).symm) (congrArg Prod.fst e) (congrArg Prod.snd e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse_drawn (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P} {n : ℕ}
    {F : Curves} {S : Finset Diagram}, N ≤ n → Belongs A L → A.card ≤ n → Capped A k →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, Signed F a) → (∀ a ∈ S, Drawn F a) → avoids A n K 3 → C*S.card < n^5 := by
  obtain ⟨m,good⟩ := count_good D
  obtain ⟨b,bad⟩ := count_bad D
  let K := C*m+1
  have kp : 0 < K := by unfold K; omega
  refine ⟨K,C*K*(m*k^2+b*k)+1,kp,?_⟩
  intro L A n F S hn inA le cap size g ok f av
  have n0 : 0 < n := by omega
  have tot : K*S.card ≤ n^3*(K*(m*n*k^2)+m*n^2) + K*(n^4*(b*k)) := by
    let U := S.filter fun a => Sound F a
    let V := S.filter fun a => ¬Sound F a
    have u : U ⊆ S := filter_subset ..
    have v : V ⊆ S := filter_subset ..
    rw [← show U.card + V.card = S.card from card_filter_add_card_filter_not (Sound F),mul_add]
    exact Nat.add_le_add (good inA le cap size (fun _ h => g _ (u h)) (fun _ h => ok _ (u h))
      (fun _ h => f _ (u h)) av (fun _ h => (mem_filter.mp h).2))
      (Nat.mul_le_mul_left _ (bad inA le cap size (fun _ h => g _ (v h))
        (fun _ h => ok _ (v h)) (fun _ h => f _ (v h)) (fun _ h => (mem_filter.mp h).2)))
  apply lt_of_mul_lt_mul_left (a := K) _ (by omega)
  calc
    K*(C*S.card) = C*(K*S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ tot
    _ = C*m*n^5 + (C*K*(m*k^2+b*k))*n^4 := by ring
    _ < C*m*n^5 + n*n^4 := Nat.add_lt_add_left
      (Nat.mul_lt_mul_of_pos_right (show C*K*(m*k^2+b*k) < n by omega) (by positivity)) _
    _ = K*n^5 := by unfold K;ring
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
namespace Diagram
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def switchI (a : Diagram) : Diagram :=
  ⟨a.p,a.d,a.w,a.q,a.h,a.b,a.r,a.z,a.x,a.v,a.u,a.t⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def switchK (a : Diagram) : Diagram :=
  ⟨a.z,a.b,a.r,a.h,a.q,a.d,a.w,a.p,a.t,a.u,a.v,a.x⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma injI : Function.Injective switchI :=
  (show Function.Involutive switchI from fun _ => rfl).injective
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma injK : Function.Injective switchK :=
  (show Function.Involutive switchK from fun _ => rfl).injective
end Diagram
variable {A : Finset P} {k : ℕ} {L : Latin} {a c : Diagram} {S : Finset Diagram}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.switchI (g : Fits L a) : Fits L a.switchI :=
  ⟨g.near₁,g.near₀,g.near₃,g.near₂,g.far₁,g.far₀,g.far₃,g.far₂⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.switchK (g : Fits L a) : Fits L a.switchK :=
  ⟨g.near₂,g.near₃,g.near₀,g.near₁,g.far₂,g.far₃,g.far₀,g.far₁⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.reconstruct (g : Fits L a) (j : Fits L c)
    (e : a.base = c.base) (k : a.anchor = c.anchor) : a = c :=
  g.recover j (congrArg Prod.fst e) (congrArg (fun t => t.2.1) e)
    (congrArg Prod.fst k) (congrArg (fun t => t.2.1) k) (congrArg (fun t => t.2.2) k)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma base_count (inA : Belongs A L) (f : Diagram → Diagram) (inj : Function.Injective f)
    (g : ∀ a ∈ S, Fits L (f a)) :
    S.card ≤ (S.image fun a => (f a).base).card * A.card^3 := by
  let T := S.image fun a => (f a).base
  have bound : S.card ≤ (T ×ˢ (A ×ˢ (A ×ˢ A))).card := by
    apply card_le_card_of_injOn (fun a => ((f a).base,(f a).anchor))
    · intro a ha
      have m := g a ha
      exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_product.mpr ⟨(inA m.near₂).1,
        mem_product.mpr ⟨(inA m.far₂).1,(inA m.near₃).2.1⟩⟩⟩
    intro a ha c hc eq
    exact inj ((g _ ha).reconstruct (g _ hc) (congrArg Prod.fst eq) (congrArg Prod.snd eq))
  rw [card_product,card_product,card_product,← mul_assoc A.card,← sq,← pow_succ] at bound
  exact bound
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma count_flat (F G H : Curve) (cap : Capped A k) (inA : Belongs A L) (col : straight L)
    (f : Diagram → Diagram) (inj : Function.Injective f) (g : ∀ a ∈ S, Fits L (f a))
    (reg : ∀ a ∈ S, Regular F (f a).p ∧ Regular G (f a).q ∧ Regular H (f a).r)
    (e : ∀ a ∈ S, ¬proper F G H (f a).base) : S.card ≤ 6*k*A.card^4 := by
  have sm : (S.image fun a => (f a).base).card ≤ 6*k*A.card := by
    refine bad_triples (F := F) (G := G) (H := H) cap inA col ?_ ?_ ?_
    · exact image_subset_iff.mpr fun a ha => (g a ha).near₀
    · intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact reg a ha
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact e a ha
  exact (base_count inA f inj g).trans ((Nat.mul_le_mul_right _ sm).trans_eq (by ring))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def PreparedFace (F : Curves) (a : Diagram) := ∀ i, Regular (F i) (a.point i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma PreparedFace.signs {F : Curves} (g : PreparedFace F a) : Signed F a :=
  fun i => ⟨(g i).1,rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem count_flat_face {F : Curves} (cap : Capped A k) (inA : Belongs A L)
    (col : straight L) (g : ∀ a ∈ S, Fits L a) (reg : ∀ a ∈ S, PreparedFace F a)
    (fail : ∀ a ∈ S, ¬Drawn F a) : S.card ≤ 24*k*A.card^4 := by
  let m := 6*k*A.card^4
  rw [show 24*k*A.card^4 = m+(m+(m+m)) by unfold m;ring]
  apply two_cases (fun a => ¬proper (F 0) (F 1) (F 2) a.base)
  · intro T ts h
    exact count_flat (F 0) (F 1) (F 2) cap inA col id Function.injective_id
      (fun _ e => g _ (ts e)) (fun _ e =>
        ⟨reg _ (ts e) 0,reg _ (ts e) 1,reg _ (ts e) 2⟩) h
  intro T ts h0
  apply two_cases (fun a => ¬proper (F 0) (F 3) (F 6) a.switchI.base)
  · intro U ut h
    have us := ut.trans ts
    exact count_flat (F 0) (F 3) (F 6) cap inA col _ Diagram.injI
      (fun _ e => (g _ (us e)).switchI) (fun _ e =>
        ⟨reg _ (us e) 0,reg _ (us e) 3,reg _ (us e) 6⟩) h
  intro U ut h1
  apply two_cases (fun a => ¬proper (F 7) (F 4) (F 2) a.switchK.base)
  · intro V vu h
    have vs := vu.trans (ut.trans ts)
    exact count_flat (F 7) (F 4) (F 2) cap inA col _ Diagram.injK
      (fun _ e => (g _ (vs e)).switchK) (fun _ e =>
        ⟨reg _ (vs e) 7,reg _ (vs e) 4,reg _ (vs e) 2⟩) h
  intro V vu h2
  have vs := vu.trans (ut.trans ts)
  refine count_flat (F 7) (F 5) (F 6) cap inA col _ (Diagram.injI.comp Diagram.injK)
    (fun _ e => (g _ (vs e)).switchK.switchI) (fun _ e =>
      ⟨reg _ (vs e) 7,reg _ (vs e) 5,reg _ (vs e) 6⟩) ?_
  intro a ha h3
  apply fail _ (vs ha)
  exact ⟨not_not.mp (h0 _ (ut (vu ha))),not_not.mp (h1 _ (vu ha)),
    Join.flip (not_not.mp (h2 _ ha)),Join.flip h3⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem sparse_regular (D k C : ℕ) : ∃ K N : ℕ, 0 < K ∧ ∀ {L : Latin} {A : Finset P}
    {F : Curves} {S : Finset Diagram}, N ≤ A.card → Belongs A L → Capped A k → straight L →
    (∀ i, (F i).totalDegree ≤ D) → (∀ a ∈ S, Fits L a) →
    (∀ a ∈ S, PreparedFace F a) → avoids A A.card K 3 → C*S.card < A.card^5 := by
  obtain ⟨K,N,kp,few⟩ := sparse_drawn D k (2*C)
  refine ⟨K,max N (2*C*(24*k)),kp,?_⟩
  intro L A F S hn inA cap col size g ok av
  let T := S.filter fun a => Drawn F a
  let U := S.filter fun a => ¬Drawn F a
  have ts : T ⊆ S := filter_subset ..
  have us : U ⊆ S := filter_subset ..
  have t : 2*C*T.card < A.card^5 := few ((le_max_left ..).trans hn) inA le_rfl cap
    size (fun _ h => g _ (ts h)) (fun _ h => (ok _ (ts h)).signs)
    (fun _ h => (mem_filter.mp h).2) av
  have u : 2*C*U.card ≤ A.card^5 := calc
    _ ≤ 2*C*(24*k*A.card^4) := Nat.mul_le_mul_left _ (count_flat_face cap inA col
      (fun _ h => g _ (us h)) (fun _ h => ok _ (us h)) (fun _ h => (mem_filter.mp h).2))
    _ = 2*C*(24*k)*A.card^4 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ ((le_max_right ..).trans hn)).trans_eq (by ring)
  rw [← show T.card+U.card = S.card from card_filter_add_card_filter_not (Drawn F)]
  nlinarith only [t,u]
end
end OrchardRoots.Web
end
section
namespace OrchardRoots
open Finset
open scoped Classical
noncomputable section
namespace Transfer
variable {I U Q : Type}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma substantial (T : Finset I) (A : Finset U) (good : I → Finset U)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ : 0 < δ)
    (ht : T.card ≤ n^2) (ha : A.card ≤ n^3) (sub : ∀ t ∈ T, good t ⊆ A)
    (many : δ * (n : ℝ)^5 ≤ ↑(∑ t ∈ T, (good t).card)) :
    ∃ S ⊆ T, δ/2 * (n : ℝ)^2 ≤ S.card ∧
      ∀ t ∈ S, δ/2 * (n : ℝ)^3 ≤ (good t).card := by
  let large (t : I) := δ/2 * (n : ℝ)^3 ≤ (good t).card
  let S := T.filter large
  refine ⟨S,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have row (t : I) (h : t ∈ T) : ((good t).card : ℝ) ≤
      (if large t then (n : ℝ)^3 else 0) + δ/2 * (n : ℝ)^3 := by
    split
    · exact le_add_of_le_of_nonneg
        (by exact_mod_cast ((card_le_card (sub t h)).trans ha)) (by positivity)
    · next hx => rw [zero_add]; exact (lt_of_not_ge hx).le
  have budget : δ * (n : ℝ)^5 ≤ S.card * (n : ℝ)^3 + (n : ℝ)^2 * (δ/2 * (n : ℝ)^3) := by
    rw [Nat.cast_sum] at many
    refine many.trans ((sum_le_sum row).trans ?_)
    rw [sum_add_distrib,← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)^3 by positivity)
  linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma avoid (D : Finset U) (loc : U → Q) (forbidden : Finset Q)
    {b : ℕ} (few : ∀ q, (D.filter (fun u => loc u = q)).card ≤ b) :
    D.card ≤ (D.filter (fun u => loc u ∉ forbidden)).card + forbidden.card * b := by
  have hm : Set.MapsTo loc (↑(D.filter (fun u => loc u ∈ forbidden))) (↑forbidden) :=
    fun _ h => (mem_filter.mp h).2
  have upper : (D.filter (fun u => loc u ∈ forbidden)).card ≤ forbidden.card * b := by
    rw [card_eq_sum_card_fiberwise hm]
    calc
      _ ≤ ∑ _ ∈ forbidden, b := by
        refine sum_le_sum fun q _ => le_trans (card_le_card ?_) (few q)
        exact filter_subset_filter _ (filter_subset ..)
      _ = _ := by rw [sum_const,smul_eq_mul]
  have h := card_filter_add_card_filter_not (s := D) (fun u => loc u ∈ forbidden)
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma popular (S : Finset I) (A : Finset U) (choices : I → Finset U)
    {B : ℝ} (hB : 0 < B) (hs : S.Nonempty) (ha : (A.card : ℝ) ≤ B)
    (sub : ∀ t ∈ S, choices t ⊆ A) {ρ : ℝ} (hr : 0 < ρ)
    (many : ∀ t ∈ S, ρ * B ≤ (choices t).card) :
    ∃ u ∈ A, ρ * S.card ≤ ((S.filter (fun t => u ∈ choices t)).card : ℝ) := by
  obtain ⟨t,ht⟩ := hs
  have pos : 0 < ((choices t).card : ℝ) := lt_of_lt_of_le (by positivity) (many t ht)
  have hn : A.Nonempty := (card_pos.mp (by exact_mod_cast pos : 0 < (choices t).card)).mono (sub t ht)
  let hits (u) := S.filter (fun t => u ∈ choices t)
  obtain ⟨u,hu,hm⟩ := A.exists_max_image (fun u => (hits u).card) hn
  refine ⟨u,hu,?_⟩
  have total : (∑ t ∈ S, (choices t).card) = ∑ a ∈ A, (hits a).card := by
    calc
      _ = ∑ t ∈ S, (A.filter (fun a => a ∈ choices t)).card := by
        refine sum_congr rfl fun i hi => congrArg card ?_
        ext x
        rw [mem_filter]
        exact ⟨fun h => ⟨sub i hi h,h⟩,fun h => h.2⟩
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun i a => a ∈ choices i)
  apply le_of_mul_le_mul_left _ hB
  calc
    _ = ∑ _ ∈ S, ρ * B := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ ∑ t ∈ S, ((choices t).card : ℝ) := sum_le_sum many
    _ = ∑ a ∈ A, ((hits a).card : ℝ) := by rw [← Nat.cast_sum,← Nat.cast_sum,total]
    _ ≤ ∑ _ ∈ A, ((hits u).card : ℝ) := sum_le_sum (fun a h => Nat.cast_le.mpr (hm a h))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem choose_many (T : Finset I) (A : Finset U) (good : I → Finset U)
    (base : I → Q) (loc : U → I → Q) (m n k : ℕ) {δ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ)
    (ht : T.card ≤ n^2) (ha : A.card ≤ n^3) (sub : ∀ t ∈ T, good t ⊆ A)
    (many : δ * (n : ℝ)^5 ≤ ↑(∑ t ∈ T, (good t).card))
    (few : ∀ t ∈ T, ∀ q, ((good t).filter fun u => loc u t = q).card ≤ k * n^2)
    (size : (m : ℝ) * k ≤ δ/4 * n) :
    ∃ S ⊆ T, δ/2 * (δ/4)^m * (n : ℝ)^2 ≤ S.card ∧
      ∃ F : Finset U, F.card = m ∧ ∀ t ∈ S,
        δ/2 * (n : ℝ)^3 ≤ (good t).card ∧
        (∀ u ∈ F, u ∈ good t ∧ loc u t ≠ base t) ∧ Set.InjOn (fun u => loc u t) (↑F) := by
  induction m with
  | zero =>
    obtain ⟨S,st,h,rich⟩ := substantial T A good hn hδ ht ha sub many
    refine ⟨S,st,by simpa using h,∅,rfl,?_⟩
    intro t hmem
    exact ⟨rich t hmem,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨S,st,hs,F,hF,valid⟩ := ih
      (le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ r))
        (Nat.cast_nonneg _)) size)
    have hpos : 0 < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hs
    have sn : S.Nonempty := card_pos.mp (by exact_mod_cast hpos)
    let bad (t : I) := insert (base t) (F.image fun u => loc u t)
    let choices (t : I) := (good t).filter (fun u => loc u t ∉ bad t)
    have sb (t) (h : t ∈ S) : choices t ⊆ A := (filter_subset ..).trans (sub t (st h))
    have baseLarge : ∀ t ∈ S, δ/2 * (n : ℝ)^3 ≤ (good t).card := fun t h => (valid t h).1
    have available (t) (h : t ∈ S) : δ/4 * (n : ℝ)^3 ≤ (choices t).card := by
      have small : (bad t).card ≤ r + 1 := by
        unfold bad
        exact (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans_eq hF) 1)
      have hle : ((good t).card : ℝ) ≤
          (choices t).card + ((bad t).card : ℝ) * ((k : ℝ) * n^2) := by
        exact_mod_cast avoid (good t) (fun u => loc u t) (bad t) (few t (st h))
      have lost : ((bad t).card : ℝ) * ((k : ℝ) * n^2) ≤ δ/4 * (n : ℝ)^3 := by
        calc
          _ = ((bad t).card : ℝ) * k * (n : ℝ)^2 := by ring
          _ ≤ (δ/4 * n) * (n : ℝ)^2 := mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (Nat.cast_nonneg _)).trans size)
            (sq_nonneg _)
          _ = _ := by ring
      linarith [baseLarge t h]
    obtain ⟨u,_,hu⟩ := popular S A choices (show 0 < (n : ℝ)^3 by positivity)
      sn (by exact_mod_cast ha) sb (show 0 < δ/4 by positivity) available
    let V := S.filter (fun t => u ∈ choices t)
    have hv : δ/2 * (δ/4)^r.succ * (n : ℝ)^2 ≤ V.card := by
      rw [pow_succ]
      exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left hs
        (show 0 ≤ δ/4 by positivity)).trans hu)
    have hne : V.Nonempty :=
      card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity) hv : 0 < (V.card : ℝ)))
    obtain ⟨v,hv'⟩ := hne
    have un : u ∉ F := fun h =>
      (mem_filter.mp (show u ∈ choices v from (mem_filter.mp hv').2)).2
        (mem_insert_of_mem (mem_image_of_mem _ h))
    refine ⟨V,(filter_subset ..).trans st,hv,insert u F,by rw [card_insert_of_notMem un,hF],?_⟩
    intro t h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hgood,hbad⟩ := mem_filter.mp h₂
    obtain ⟨hrich,hvalid,hinj⟩ := valid t h₁
    have fresh (w) (hw : w ∈ F) : loc u t ≠ loc w t :=
      fun e => hbad (mem_insert_of_mem (mem_image.mpr ⟨w,hw,e.symm⟩))
    refine ⟨hrich,?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact ⟨hgood,fun e => hbad (mem_insert.mpr (.inl e))⟩
      · exact hvalid w hw'
    · intro w hw y hy e
      rcases mem_insert.mp hw with rfl | hww <;> rcases mem_insert.mp hy with rfl | hyy
      · rfl
      · exact (fresh _ hyy e).elim
      · exact (fresh _ hww e.symm).elim
      · exact hinj hww hyy e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packing {W : Type} (V : Finset I) (A : Finset W) (loc : W → I → Q)
    (K : ℕ) (ha : A.Nonempty)
    (few : ∀ j ∈ A, ∀ q, (V.filter (fun t => loc j t = q)).card ≤ K) :
    ∃ R ⊆ V, V.card ≤ R.card * (A.card^2 * K) ∧
      ∀ u ∈ R, ∀ v ∈ R, ∀ i ∈ A, ∀ j ∈ A, loc i u = loc j v → u = v := by
  let ok (R : Finset I) := ∀ u ∈ R, ∀ v ∈ R, ∀ i ∈ A, ∀ j ∈ A, loc i u = loc j v → u = v
  let pool := V.powerset.filter ok
  have empty : ∅ ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [ok]⟩
  obtain ⟨R,hr,maximal⟩ := pool.exists_max_image card ⟨∅,empty⟩
  have rv : R ⊆ V := mem_powerset.mp (mem_filter.mp hr).1
  have good : ok R := (mem_filter.mp hr).2
  let nb (u : I) := A.biUnion (fun i => A.biUnion (fun j =>
    V.filter (fun t => loc j t = loc i u)))
  have covered : V ⊆ R.biUnion nb := by
    intro t ht
    by_contra bad
    have disj (u) (hu : u ∈ R) (i) (hi : i ∈ A) (j) (hj : j ∈ A) : loc j t ≠ loc i u :=
      fun e => bad (mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr
        ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ht,e⟩⟩⟩⟩)
    have expand : ok (insert t R) := by
      intro u hu v hv i hi j hj e
      rcases mem_insert.mp hu with rfl | h₁ <;> rcases mem_insert.mp hv with rfl | h₂
      · rfl
      · exact (disj v h₂ j hj i hi e).elim
      · exact (disj u h₁ i hi j hj e.symm).elim
      · exact good u h₁ v h₂ i hi j hj e
    have ht' : t ∉ R := fun h => disj t h _ ha.choose_spec _ ha.choose_spec rfl
    have h := maximal (insert t R)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht rv),expand⟩)
    rw [card_insert_of_notMem ht'] at h
    omega
  have row (u : I) : (nb u).card ≤ A.card^2 * K := by
    calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ A, A.card * K := by
        refine sum_le_sum fun i _ => card_biUnion_le.trans ?_
        exact (sum_le_sum (fun j hj => few j hj (loc i u))).trans_eq (by rw [sum_const,smul_eq_mul])
      _ = _ := by rw [sum_const,smul_eq_mul,sq,mul_assoc]
  refine ⟨R,rv,?_,good⟩
  calc
    _ ≤ _ := card_le_card covered
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ R, A.card^2 * K := sum_le_sum fun u _ => row u
    _ = _ := by rw [sum_const,smul_eq_mul]
end Transfer
end
end OrchardRoots
end
section
namespace OrchardRoots.Energy
open Finset Green69 LatinTable
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Pt := ℝ × ℝ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Line := AffineSubspace ℝ Pt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Row := Record Pt Pt Pt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Key := Anchor Pt Pt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Table := LatinTable Pt Pt Pt
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def lineOf (t : Row) : Line := line[ℝ, t.1, t.2.1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def mark (t : Row) : Fin 3 → Pt := ![t.1,t.2.1,t.2.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Planar (A : Finset Pt) (k : ℕ) (L : Table) : Prop where
  cap : AtMostOnLine k A
  rows : L.A ⊆ A
  cols : L.B ⊆ A
  out : L.C ⊆ A
  one : Disjoint L.A L.B
  two : Disjoint L.A L.C
  three : Disjoint L.B L.C
  col : ∀ t ∈ L.T, t.2.2 ∈ line[ℝ, t.1, t.2.1]
variable {A : Finset Pt} {k : ℕ} {L : Table}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Planar.valid (h : Planar A k L) (t : Row) (ht : t ∈ L.T) :
    Function.Injective (mark t) ∧ (∀ i, mark t i ∈ A ∧ mark t i ∈ lineOf t) ∧
      lineOf t = line[ℝ, mark t 0, mark t 1] := by
  rcases t with ⟨x,y,z⟩
  obtain ⟨hx,hy,hz⟩ := (show x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C by simpa using L.sub ht)
  have xy : x ≠ y := fun e => disjoint_left.mp h.one hx (e.symm ▸ hy)
  have xz : x ≠ z := fun e => disjoint_left.mp h.two hx (e.symm ▸ hz)
  have yz : y ≠ z := fun e => disjoint_left.mp h.three hy (e.symm ▸ hz)
  refine ⟨?_,?_,rfl⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [mark,xy,Ne.symm xy,xz,Ne.symm xz,yz,Ne.symm yz]
  · intro i
    fin_cases i
    · exact ⟨h.rows hx,left_mem_affineSpan_pair _ _ _⟩
    · exact ⟨h.cols hy,right_mem_affineSpan_pair _ _ _⟩
    · exact ⟨h.out hz,h.col _ ht⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def onLine (A : Finset Pt) (L : Table) (ℓ : Line) : Finset Pt :=
  if ℓ ∈ L.T.image lineOf then A.filter (fun x => x ∈ ℓ) else ∅
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Planar.cap_line (h : Planar A k L) (ℓ : Line) : (onLine A L ℓ).card ≤ k := by
  unfold onLine
  split
  · next e =>
    obtain ⟨t,_,rfl⟩ := mem_image.mp e
    apply h.cap _ (filter_subset ..)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨t.1,t.2.1 -ᵥ t.1, fun a ha => ?_⟩
    have ha' : a ∈ line[ℝ,t.1,t.2.1] := (mem_filter.mp ha).2
    rw [← vsub_vadd a t.1,vadd_left_mem_affineSpan_pair] at ha'
    obtain ⟨r,hr⟩ := ha'
    exact ⟨r,by rw [hr,vsub_vadd]⟩
  · simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Planar.first_two (h : Planar A k L) {t : Row} (ht : t ∈ L.T)
    {ℓ : Line} (he : lineOf t = ℓ) : t.1 ∈ onLine A L ℓ ∧ t.2.1 ∈ onLine A L ℓ := by
  subst ℓ
  rw [onLine,if_pos (mem_image_of_mem _ ht)]
  exact ⟨mem_filter.mpr ((h.valid _ ht).2.1 0),mem_filter.mpr ((h.valid _ ht).2.1 1)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def choices (L : Table) (t : Row) := L.anchors.filter (fun u => L.usable u t)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Planar.collision (h : Planar A k L) (t : Row) (ℓ : Line) :
    ((choices L t).filter (fun u => lineOf (L.dest u t) = ℓ)).card ≤ k * A.card^2 := by
  let hits (x : Pt) := L.anchors.filter (fun u => L.jump u t.1 x)
  have sub : (choices L t).filter (fun u => lineOf (L.dest u t) = ℓ) ⊆
      (onLine A L ℓ).biUnion hits := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    obtain ⟨ha,um⟩ := mem_filter.mp h₁
    have spec := L.dest_spec um
    exact mem_biUnion.mpr ⟨(L.dest u t).1,(h.first_two spec.2.1 h₂).1,
      mem_filter.mpr ⟨ha,spec.2.2.2.1⟩⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ onLine A L ℓ, L.B.card ^ 2 := sum_le_sum (fun x _ => L.jump_bound t.1 x)
    _ = (onLine A L ℓ).card * L.B.card^2 := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul (h.cap_line ℓ) (Nat.pow_le_pow_left (card_le_card h.cols) 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def transfer (L : Table) (a : Option Key) (t : Row) : Row :=
  match a with
  | none => t
  | some u => L.dest u t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def slots (F : Finset Key) : Finset (Option Key) := insert none (F.image some)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slot_count (F : Finset Key) : (slots F).card = F.card+1 := by
  rw [slots,card_insert_of_notMem (by simp),card_image_of_injective F (show Function.Injective (@some Key) from fun _ _ e => Option.some.inj e)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slot_none (F : Finset Key) : none ∈ slots F := mem_insert_self ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma slot_some {F : Finset Key} {a : Key} (ha : a ∈ F) : some a ∈ slots F :=
  mem_insert_of_mem (mem_image_of_mem _ ha)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Aligned (L : Table) (S : Finset Row) (F : Finset Key) : Prop where
  sub : S ⊆ L.T
  usable : ∀ t ∈ S, ∀ u ∈ F, L.usable u t
  left : ∀ t ∈ S, ∀ u ∈ F, lineOf (L.dest u t) ≠ lineOf t
  sep : ∀ t ∈ S, Set.InjOn (fun u => lineOf (L.dest u t)) (↑F)
variable {S : Finset Row} {F : Finset Key}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Aligned.valid (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F)
    {t : Row} (ht : t ∈ S) : transfer L w t ∈ L.T := by
  cases w with
  | none => exact p.sub ht
  | some u =>
    have hu : u ∈ F := by simpa [slots] using hw
    exact (L.dest_spec (p.usable _ ht _ hu)).2.1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Aligned.injective (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F) :
    Set.InjOn (transfer L w) (↑S) := by
  cases w with
  | none => exact fun _ _ _ _ e => e
  | some u =>
    intro t ht v hv e
    have hu : u ∈ F := by simpa [slots] using hw
    have eq : L.dest u t = L.dest u v := e
    obtain ⟨x,y,z⟩ := L.aligned (p.usable t ht u hu) (p.usable v hv u hu)
    exact Prod.ext (x.mp (by rw [eq])) (Prod.ext (y.mp (by rw [eq])) (z.mp (by rw [eq])))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Aligned.distinct (p : Aligned L S F) {t : Row} (ht : t ∈ S)
    {a b : Option Key} (ha : a ∈ slots F) (hb : b ∈ slots F)
    (e : lineOf (transfer L a t) = lineOf (transfer L b t)) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (p.left t ht _ (by simpa [slots] using hb) e.symm).elim
  · exact (p.left t ht _ (by simpa [slots] using ha) e).elim
  · exact congrArg some (p.sep t ht (by simpa [slots] using ha) (by simpa [slots] using hb) e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Aligned.marks (p : Aligned L S F) {a : Key} (ha : a ∈ F)
    (i : Fin 3) (t : Row) (ht : t ∈ S) (v : Row) (hv : v ∈ S) :
    mark (L.dest a t) i = mark (L.dest a v) i ↔ mark t i = mark v i := by
  obtain ⟨x,y,z⟩ := L.aligned (p.usable t ht _ ha) (p.usable v hv _ ha)
  fin_cases i
  · exact x
  · exact y
  · exact z
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Planar.fiber (h : Planar A k L) (p : Aligned L S F) {w : Option Key} (hw : w ∈ slots F)
    (ℓ : Line) : (S.filter (fun t => lineOf (transfer L w t) = ℓ)).card ≤ k^2 := by
  calc
    _ ≤ (onLine A L ℓ ×ˢ onLine A L ℓ).card := by
      apply card_le_card_of_injOn (fun t => ((transfer L w t).1,(transfer L w t).2.1))
      · intro t ht
        obtain ⟨ht',e⟩ := mem_filter.mp ht
        exact mem_product.mpr (h.first_two (p.valid hw ht') e)
      · intro t ht v hv e
        obtain ⟨t₁,_⟩ := mem_filter.mp ht
        obtain ⟨v₁,_⟩ := mem_filter.mp hv
        apply p.injective hw t₁ v₁
        have ht' := p.valid hw t₁
        have hv' := p.valid hw v₁
        change ((transfer L w t).1,(transfer L w t).2.1) =
          ((transfer L w v).1,(transfer L w v).2.1) at e
        generalize transfer L w t = x at ht' e ⊢
        generalize transfer L w v = y at hv' e ⊢
        rcases x with ⟨u,i,g⟩
        rcases y with ⟨v,j,h⟩
        change (u,i) = (v,j) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [L.xy _ _ _ _ ht' hv']
    _ = (onLine A L ℓ).card^2 := by rw [card_product,sq]
    _ ≤ _ := Nat.pow_le_pow_left (h.cap_line ℓ) 2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def actual (L : Table) (w : Option Key × Row) := lineOf (transfer L w.1 w.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure Packed (L : Table) (S : Finset Row) (F : Finset Key) : Prop extends Aligned L S F where
  unique : Set.InjOn (actual L) (↑(slots F ×ˢ S))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Planar.pack (h : Planar A k L) (p : Aligned L S F) :
    ∃ R ⊆ S, S.card ≤ R.card * ((F.card + 1)^2 * k^2) ∧ Packed L R F := by
  obtain ⟨R,rs,large,uniq⟩ := Transfer.packing S (slots F)
    (fun w t => lineOf (transfer L w t)) (k^2) ⟨none,slot_none _⟩
    (fun _ hw => h.fiber p hw)
  rw [slot_count] at large
  refine ⟨R,rs,large,⟨⟨rs.trans p.sub,fun t ht => p.usable t (rs ht),
    fun t ht => p.left t (rs ht),fun t ht => p.sep t (rs ht)⟩,?_⟩⟩
  rintro ⟨i,u⟩ hu ⟨j,v⟩ hv e
  obtain ⟨hi,h₁⟩ := mem_product.mp hu
  obtain ⟨hj,h₂⟩ := mem_product.mp hv
  have eq := uniq u h₁ v h₂ i hi j hj e
  subst v
  exact Prod.ext (p.distinct (rs h₁) hi hj e) rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def scale (δ : ℝ) (k m : ℕ) : ℝ :=
  (δ/2 * (δ/4)^m) / (((m : ℝ)+1)^2 * (k : ℝ)^2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma scale_pos {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k) (m : ℕ) : 0 < scale δ k m := by
  unfold scale
  positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem many_joins (h : Planar A k L) {δ : ℝ} (hδ : 0 < δ) (hk : 0 < k)
    (m : ℕ) (hn : 0 < A.card) (size : (m : ℝ) * k ≤ δ/4 * A.card)
    (many : δ * (A.card : ℝ)^5 ≤ L.energy) :
    ∃ (R : Finset Row) (F : Finset Key), F.card = m ∧
      scale δ k m * (A.card : ℝ)^2 ≤ R.card ∧ Packed L R F := by
  have ht : L.T.card ≤ A.card^2 := by
    rw [sq]
    exact L.size.trans (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have ha : L.anchors.card ≤ A.card^3 := by
    rw [anchors,card_product,card_product,show A.card^3 = A.card * (A.card * A.card) by ring]
    exact Nat.mul_le_mul (card_le_card h.rows)
      (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  obtain ⟨S,st,hs,F,hF,good⟩ := Transfer.choose_many L.T L.anchors (choices L)
    lineOf (fun u t => lineOf (L.dest u t)) m A.card k hn hδ ht ha
    (fun _ _ => filter_subset ..) (many.trans (Nat.cast_le.mpr L.energy_le_moves))
    (fun t _ => h.collision t) size
  have aligned : Aligned L S F := ⟨st,
    fun t ht u hu => (mem_filter.mp ((good t ht).2.1 u hu).1).2,
    fun t ht u hu => ((good t ht).2.1 u hu).2,fun t ht => (good t ht).2.2⟩
  obtain ⟨R,_,bound,hr⟩ := h.pack aligned
  refine ⟨R,F,hF,?_,hr⟩
  rw [scale,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [hF] at bound
  exact hs.trans (by exact_mod_cast bound)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def decoded (L : Table) (S : Finset Row) (F : Finset Key) (ℓ : Line) :=
  Function.invFunOn (actual L) (↑(slots F ×ˢ S)) ℓ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def points (L : Table) (S : Finset Row) (F : Finset Key) (ℓ : Line) :=
  let w := decoded L S F ℓ
  mark (transfer L w.1 w.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def send (L : Table) (S : Finset Row) (F : Finset Key) (a : Key) (ℓ : Line) : Line :=
  actual L (some a,(decoded L S F ℓ).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.decode (p : Packed L S F) {i : Option Key} (hi : i ∈ slots F)
    {t : Row} (ht : t ∈ S) : decoded L S F (actual L (i,t)) = (i,t) :=
  p.unique.leftInvOn_invFunOn (show (i,t) ∈ slots F ×ˢ S from mem_product.mpr ⟨hi,ht⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.code (p : Packed L S F) {i : Option Key} (hi : i ∈ slots F)
    {t : Row} (ht : t ∈ S) :
    points L S F (actual L (i,t)) = mark (transfer L i t) := by
  simp only [points,p.decode hi ht]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.base (p : Packed L S F) {t : Row} (ht : t ∈ S) :
    points L S F (lineOf t) = mark t := p.code (slot_none _) ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.apply (p : Packed L S F) (u : Key) {t : Row} (ht : t ∈ S) :
    send L S F u (lineOf t) = actual L (some u,t) := by
  change actual L (some u,(decoded L S F (actual L (none,t))).2) = _
  rw [p.decode (slot_none _) ht]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.separated (p : Packed L S F) {a b : Key} (ha : a ∈ F) (hb : b ∈ F)
    {t v : Row} (ht : t ∈ S) (hv : v ∈ S)
    (e : send L S F a (lineOf t) = send L S F b (lineOf v)) : a = b := by
  rw [p.apply _ ht,p.apply _ hv] at e
  exact Option.some.inj (Prod.mk.inj (p.unique (mem_product.mpr ⟨slot_some ha,ht⟩)
    (mem_product.mpr ⟨slot_some hb,hv⟩) e)).1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.disjoint (p : Packed L S F) {a : Key} (ha : a ∈ F) {t : Row} (ht : t ∈ S) :
    send L S F a (lineOf t) ∉ S.image lineOf := by
  rw [p.apply _ ht]
  intro h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  have eq : (none,v) = (some a,t) :=
    p.unique (mem_product.mpr ⟨slot_none _,hv⟩) (mem_product.mpr ⟨slot_some ha,ht⟩) e
  cases eq
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Packed.to_lines (p : Packed L S F) (h : Planar A k L) (sn : S.Nonempty) :
    ∃ (T : Finset Line) (g : Line → Fin 3 → Pt),
      (∀ ℓ ∈ T, Function.Injective (g ℓ) ∧ (∀ i, g ℓ i ∈ A ∧ g ℓ i ∈ ℓ) ∧
        ℓ = line[ℝ, g ℓ 0, g ℓ 1]) ∧
      ∃ D ⊆ T, D.card = S.card ∧ ∃ G : Finset (Line → Line), G.card = F.card ∧
        (∀ f ∈ G, (∀ u ∈ D, f u ∈ T ∧ f u ∉ D ∧ g (f u) 1 = g u 1) ∧
          ∀ i, ∀ u ∈ D, ∀ v ∈ D, g (f u) i = g (f v) i ↔ g u i = g v i) ∧
        (∀ f ∈ G, ∀ j ∈ G, ∀ u ∈ D, ∀ v ∈ D, f u = j v → f = j) := by
  let T := (slots F ×ˢ S).image (actual L)
  have inside {i : Option Key} (hi : i ∈ slots F) {t : Row} (ht : t ∈ S) :
      actual L (i,t) ∈ T := mem_image_of_mem _ (mem_product.mpr ⟨hi,ht⟩)
  refine ⟨T,points L S F,?_,S.image lineOf,?_,?_,F.image (send L S F),?_,?_,?_⟩
  · intro ℓ hl
    obtain ⟨⟨i,t⟩,hit,rfl⟩ := mem_image.mp hl
    obtain ⟨hi,ht⟩ := mem_product.mp hit
    rw [p.code hi ht]
    exact h.valid _ (p.toAligned.valid hi ht)
  · intro ℓ hl
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
    exact inside (slot_none _) ht
  · apply card_image_of_injOn
    intro t ht v hv e
    have eq : (none,t) = (none,v) :=
      p.unique (mem_product.mpr ⟨slot_none _,ht⟩) (mem_product.mpr ⟨slot_none _,hv⟩) e
    exact (Prod.mk.inj eq).2
  · apply card_image_of_injOn
    intro a ha b hb e
    obtain ⟨w,hw⟩ := sn
    exact p.separated ha hb hw hw (congrFun e _)
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    constructor
    · intro ℓ hl
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
      refine ⟨by rw [p.apply _ ht]; exact inside (slot_some ha) ht,p.disjoint ha ht,?_⟩
      rw [p.apply _ ht,p.code (slot_some ha) ht,p.base ht]
      exact (L.dest_spec (p.usable _ ht _ ha)).2.2.1.symm
    · intro i ℓ hl d hd
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hl
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
      rw [p.apply _ ht,p.apply _ hv,p.code (slot_some ha) ht,p.code (slot_some ha) hv,
          p.base ht,p.base hv]
      exact p.toAligned.marks ha i t ht v hv
  · intro f hf j hj u hu v hv e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact congrArg (send L S F) (p.separated ha hb ht hw e)
end
end OrchardRoots.Energy
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
variable {A : Finset P} {k : ℕ} {L : Latin} {a : Diagram} {p q r : P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flipXY (L : Latin) : Latin where
  A := L.B
  B := L.A
  C := L.C
  T := (L.B ×ˢ (L.A ×ˢ L.C)).filter fun t => (t.2.1,t.1,t.2.2) ∈ L.T
  sub := filter_subset ..
  xy := fun _ _ _ _ h g => L.xy _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  xz := fun _ _ _ _ h g => L.yz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  yz := fun _ _ _ _ h g => L.xz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def flipXZ (L : Latin) : Latin where
  A := L.C
  B := L.B
  C := L.A
  T := (L.C ×ˢ (L.B ×ˢ L.A)).filter fun t => (t.2.2,t.2.1,t.1) ∈ L.T
  sub := filter_subset ..
  xy := fun _ _ _ _ h g => L.yz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  xz := fun _ _ _ _ h g => L.xz _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
  yz := fun _ _ _ _ h g => L.xy _ _ _ _ (mem_filter.mp h).2 (mem_filter.mp g).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma toXY (h : (p,q,r) ∈ L.T) : (q,p,r) ∈ (flipXY L).T := by
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨j,mem_product.mpr ⟨i,l⟩⟩,h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma toXZ (h : (p,q,r) ∈ L.T) : (r,q,p) ∈ (flipXZ L).T := by
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨l,mem_product.mpr ⟨j,i⟩⟩,h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma validXY (h : Energy.Planar A k L) : Energy.Planar A k (flipXY L) := by
  refine ⟨h.cap,h.cols,h.rows,h.out,h.one.symm,h.three,h.two,?_⟩
  rintro ⟨q,p,r⟩ e
  have m : (p,q,r) ∈ L.T := (mem_filter.mp e).2
  change r ∈ line[ℝ,q,p]
  rw [Set.pair_comm]
  exact h.col _ m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma validXZ (h : Energy.Planar A k L) : Energy.Planar A k (flipXZ L) := by
  refine ⟨h.cap,h.out,h.cols,h.rows,h.three.symm,h.two.symm,h.one.symm,?_⟩
  rintro ⟨r,q,p⟩ e
  have m : (p,q,r) ∈ L.T := (mem_filter.mp e).2
  have n : r ≠ q := (h.valid _ m).1.ne (show (2:Fin 3) ≠ 1 by decide)
  have eq : line[ℝ,r,q] = line[ℝ,p,q] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (h.col _ m) (right_mem_affineSpan_pair ..) n
  change p ∈ line[ℝ,r,q]
  rw [eq]
  exact left_mem_affineSpan_pair ..
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.xy (a : Diagram) : Diagram :=
  ⟨a.q,a.p,a.r,a.x,a.z,a.t,a.u,a.b,a.d,a.w,a.v,a.h⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Diagram.xz (a : Diagram) : Diagram :=
  ⟨a.r,a.q,a.p,a.b,a.d,a.h,a.z,a.w,a.u,a.x,a.t,a.v⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Diagram.injXY : Function.Injective Diagram.xy :=
  (show Function.Involutive Diagram.xy from fun _ => rfl).injective
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Diagram.injXZ : Function.Injective Diagram.xz :=
  (show Function.Involutive Diagram.xz from fun _ => rfl).injective
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.xy (h : Fits L a) : Fits (flipXY L) a.xy :=
  ⟨toXY h.near₀,toXY h.far₀,toXY h.near₂,toXY h.far₂,
    toXY h.near₁,toXY h.far₁,toXY h.near₃,toXY h.far₃⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Fits.xz (h : Fits L a) : Fits (flipXZ L) a.xz :=
  ⟨toXZ h.near₀,toXZ h.near₂,toXZ h.near₁,toXZ h.near₃,
    toXZ h.far₀,toXZ h.far₂,toXZ h.far₁,toXZ h.far₃⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rotate (H : Energy.Planar A k L) (i : Fin 8) :
    ∃ (M : Latin) (f : Diagram → Diagram), Energy.Planar A k M ∧ Function.Injective f ∧
      (∀ a, Fits L a → Fits M (f a)) ∧ ∀ a, (f a).p = a.point i := by
  fin_cases i
  · exact ⟨L,id,H,Function.injective_id,fun _ h => h,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY,fun _ h => h.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXZ H,Diagram.injXZ,fun _ h => h.xz,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp Diagram.injI,fun _ h => h.switchI.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp Diagram.injK,fun _ h => h.switchK.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXY H,Diagram.injXY.comp (Diagram.injI.comp Diagram.injK),
      fun _ h => h.switchK.switchI.xy,fun _ => rfl⟩
  · exact ⟨_,_,validXZ H,Diagram.injXZ.comp Diagram.injI,fun _ h => h.switchI.xz,fun _ => rfl⟩
  exact ⟨_,_,H,Diagram.injK,fun _ h => h.switchK,fun _ => rfl⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma valid_all (H : Energy.Planar A k L) : Belongs A L := by
  intro p q r m
  obtain ⟨i,j,l⟩ : p ∈ L.A ∧ q ∈ L.B ∧ r ∈ L.C := by simpa using L.sub m
  exact ⟨H.rows i,H.cols j,H.out l⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma valid_lines (H : Energy.Planar A k L) : straight L := by
  intro p q r m
  obtain ⟨s,e⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (H.col _ m)
  change AffineMap.lineMap p q s = r at e
  rw [← e]
  simp only [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,wedge,Prod.fst_sub,
    Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def First (k : ℕ) : Prop :=
  ∀ C : ℕ, 0 < C → ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {A : Finset P} {L : Latin}
    {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
    (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
    ∃ F : Curve, F.totalDegree ≤ D ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
      ∀ a ∈ T, Regular F a.p
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma weaken {A : Finset P} {n K K' d : ℕ} (h : avoids A n K d) (e : K' ≤ K) :
    avoids A n K' d :=
  fun f f0 fd => (Nat.mul_le_mul_right _ e).trans (h f f0 fd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma collect {k : ℕ} (h : First k) (I : Finset (Fin 8)) :
    ∀ C : ℕ, 0 < C → ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {A : Finset P} {L : Latin}
      {S : Finset Diagram}, N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ F : Curves, (∀ i, (F i).totalDegree ≤ D) ∧ ∃ T ⊆ S, A.card^5 ≤ B*T.card ∧
        ∀ a ∈ T, ∀ i ∈ I, Regular (F i) (a.point i) := by
  induction I using Finset.induction_on with
  | empty =>
    intro C cp
    refine ⟨0,C,1,0,cp,by decide,?_⟩
    intro A L S _ _ _ _ big
    exact ⟨fun _ => 0,by simp,S,Subset.rfl,big,by simp⟩
  | @insert i I ni ih =>
    intro C cp
    obtain ⟨d,b,k₀,n,bp,kp,step⟩ := ih C cp
    obtain ⟨D,B,K,N,Bp,_,more⟩ := h b bp
    refine ⟨max d D,B,max k₀ K,max n N,Bp,kp.trans_le (le_max_left ..),?_⟩
    intro A L S hn g av good big
    obtain ⟨F,fd,T,ts,tb,reg⟩ := step ((le_max_left ..).trans hn) g
      (weaken av (le_max_left ..)) good big
    obtain ⟨M,f,gm,inj,ok,eq⟩ := rotate g i
    have sub : ∀ a ∈ T.image f, Fits M a := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ok _ (good _ (ts ha))
    rw [← card_image_of_injective T inj] at tb
    obtain ⟨G,gd,V,vt,vb,vreg⟩ := more ((le_max_right ..).trans hn) gm
      (weaken av (le_max_right ..)) sub tb
    let U := T.filter fun a => f a ∈ V
    have ut : U ⊆ T := filter_subset ..
    have vu : V ⊆ U.image f := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (vt ha)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,ha⟩)
    refine ⟨Function.update F i G,?_,U,ut.trans ts,
      vb.trans (Nat.mul_le_mul_left _ ((card_le_card vu).trans card_image_le)),?_⟩
    · intro j
      by_cases e : j = i
      · rw [e,Function.update_self]
        exact gd.trans (le_max_right ..)
      rw [Function.update_of_ne e]
      exact (fd j).trans (le_max_left ..)
    intro a ha j hj
    rcases mem_insert.mp hj with e|l
    · rw [e,Function.update_self,← eq]
      exact vreg _ (mem_filter.mp ha).2
    rw [Function.update_of_ne (show j ≠ i from by
      intro e
      subst j
      exact ni l)]
    exact reg _ (ut ha) _ l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cubes_sparse {k : ℕ} (h : First k) (C : ℕ) (cp : 0 < C) :
    ∃ K N : ℕ, 0 < K ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Energy.Planar A k L → avoids A A.card K 3 →
      (∀ a ∈ S, Fits L a) → C*S.card < A.card^5 := by
  obtain ⟨D,B,k₀,n,_,kp,extract⟩ := collect h univ C cp
  obtain ⟨K,N,_,sparse⟩ := sparse_regular D k B
  refine ⟨max k₀ K,max n N,kp.trans_le (le_max_left ..),?_⟩
  intro A L S hn g av good
  by_contra! big
  obtain ⟨F,fd,T,ts,tb,reg⟩ := extract ((le_max_left ..).trans hn) g
    (weaken av (le_max_left ..)) good big
  exact tb.not_gt (sparse ((le_max_right ..).trans hn) (valid_all g)
    (capped_of_green g.cap) (valid_lines g) fd (fun _ ha => good _ (ts ha))
    (fun _ ha i => reg _ ha i (mem_univ i)) (weaken av (le_max_right ..)))
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
variable {I ι : Type} {A : Finset P} {S : Finset I} {x z : I → ι → P} {y : I → P}
  {s : I → ι → ℝ} {K n r : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def price (K : ℕ) : ℕ → ℕ
  | 0 => K
  | r+1 => (2*price K r)^2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma price_pos (r : ℕ) (kp : 0 < K) : 0 < price K r := by
  induction r with
  | zero => exact kp
  | succ r ih => rw [price]; positivity
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma price_up (K r : ℕ) : price K r ≤ price K (r+1) := by
  rw [price]
  nlinarith [Nat.le_mul_self (2*price K r)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Frame (G : Curve) (b : Fin r → ι → P) (w : ι → P) (Y : Fin r → P) :=
  ∀ j, Regular G (Y j) ∧ ∃ t, Cell w (b j) (Y j) t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma cut_rows (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (av : avoids A n (2*K) 3) (Y : (ι → P) → Fin r → P) :
    ∃ b : ι → P, ∃ p : (ι → P) → P, ∃ T ⊆ S, n^2 ≤ (2*K)^2*T.card ∧
      ∀ a ∈ T, (∃ c ∈ S, x c = x a ∧ z c = b ∧ y c = p (x a)) ∧
        (restDim (push (p (x a)) (Y (x a))) = 0 ∨
        restDim (push (p (x a)) (Y (x a))) < restDim (Y (x a))) := by
  choose F nf fd cut using fun w => test_conic (Y w)
  let keep := fun a => value (F (x a)) (y a) ≠ 0
  let R := S.filter keep
  have rs : R ⊆ S := filter_subset ..
  have many : n^2 ≤ 2*K*R.card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    refine av.few le_rfl _ (nf w) ((fd w).trans (by decide)) y
      ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
      (fun a ha => o.my a (row_mem.mp (mem_filter.mp ha).1).1) ?_
    intro a ha
    obtain ⟨h,e⟩ := mem_filter.mp ha
    rw [← (row_mem.mp h).2]
    exact not_not.mp e
  obtain ⟨b,_,T,tr,dt,hb⟩ := many_neighbors x z (dense_nonempty hn many)
    (((o.sub rs).xn i).trans an) (((o.sub rs).zn i).trans an) (o.sub rs).pair
  have get (w : ι → P) (h : ∃ a ∈ T, x a = w) :
      ∃ p : P, ∃ c ∈ R, x c = w ∧ z c = b ∧ y c = p := by
    obtain ⟨a,ha,rfl⟩ := h
    obtain ⟨c,hc,xc,zc⟩ := hb a ha
    exact ⟨y c,c,hc,xc,zc,rfl⟩
  choose! p hp using get
  refine ⟨b,p,T,tr.trans rs,kept_size hn many dt,?_⟩
  intro a ha
  obtain ⟨c,hc,xc,zc,yc⟩ := hp (x a) ⟨a,ha,rfl⟩
  refine ⟨⟨c,rs hc,xc,zc,yc⟩,cut _ _ ?_⟩
  rw [← xc,← show y c = p (x c) by rw [xc,yc]]
  exact (mem_filter.mp hc).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem choose_pivots (o : Table A S x z y s) (i : ι) (an : A.card ≤ n) (hn : 0 < n)
    (dense : n^2 ≤ K*S.card) (G : Curve) (reg : ∀ a ∈ S, Regular G (y a))
    (r : ℕ) (av : avoids A n (2*price K r) 3) :
    ∃ (b : Fin r → ι → P) (Y : (ι → P) → Fin r → P), ∃ T ⊆ S, n^2 ≤ price K r*T.card ∧
      ∀ a ∈ T, Frame G b (x a) (Y (x a)) ∧ restDim (Y (x a)) ≤ dimQ-r := by
  induction r with
  | zero =>
    refine ⟨0,0,S,Subset.rfl,dense,fun a _ => ⟨fun j => Fin.elim0 j,?_⟩⟩
    exact Submodule.finrank_mono (conics_le _)
  | succ r ih =>
    have av' := weaken av (Nat.mul_le_mul_left 2 (price_up K r))
    obtain ⟨b,Y,T,ts,dt,h⟩ := ih av'
    obtain ⟨c,p,U,ut,du,u⟩ := cut_rows (o.sub ts) i an hn dt av' Y
    refine ⟨push c b,fun w => push (p w) (Y w),U,ut.trans ts,du,?_⟩
    intro a ha
    obtain ⟨fr,dim⟩ := h a (ut ha)
    obtain ⟨⟨e,he,ex,ez,ey⟩,de⟩ := u a ha
    refine ⟨?_,by
      change restDim (push (p (x a)) (Y (x a))) ≤ dimQ-(r+1)
      rcases de with h0|h0 <;> omega⟩
    intro j
    cases j using Fin.cases with
    | zero =>
      simp only [push_head,← ex,← ez]
      rw [show p (x e) = y e by rw [ex,ey]]
      exact ⟨reg e (ts he),_,o.cell e (ts he)⟩
    | succ j =>
      simp only [push_tail]
      exact fr j
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
variable {ι : Type} {x z u v : ι → P} {s : ι → ℝ} {p : Mark ℝ} {w : P}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Reply (x z : ι → P) (p : Mark ℝ) (u : ι → P) : Prop :=
  ∃ w : P, p.2.1*w.1 + p.2.2*w.2 = 0 ∧
    ∀ i, wedge (u i-w) (z i-p.1) = wedge (x i-p.1) w
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma answer {y : P} (o : Cell x z y s) (i : ι)
    (e : wedge (u i-w) (z i-y) = wedge (x i-y) w) :
    wedge (x i-y) w = s i * wedge (x i-y) (u i) := by
  rw [(o.on i).1,(o.on i).2,wedge_smul',wedge_smul,wedge_swap] at e
  rw [(o.on i).1,wedge_smul,wedge_smul]
  simp only [wedge,Prod.fst_sub,Prod.snd_sub] at e ⊢
  linear_combination (s i-1) * e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma vanishes (o : Cell x z p.1 s) (nz : p.2 ≠ 0) (a : Reply x z p u)
    (b : Reply x z p v) (i j : ι) : value (quad x u v i j) p.1 = 0 := by
  obtain ⟨w,hw,h⟩ := a
  obtain ⟨t,ht,g⟩ := b
  have det : wedge w t = 0 := by
    unfold wedge
    by_cases l : p.2.1 = 0
    · have m : p.2.2 ≠ 0 := fun e => nz (Prod.ext l e)
      apply (mul_eq_zero.mp (show p.2.2 * (w.1*t.2-w.2*t.1) = 0 by
        linear_combination w.1 * ht - t.1 * hw)).resolve_left m
    exact (mul_eq_zero.mp (show p.2.1 * (w.1*t.2-w.2*t.1) = 0 by
      linear_combination t.2 * hw - w.2 * ht)).resolve_left l
  rw [quad_eval]
  apply (mul_eq_zero.mp (show s i * s j * wedge (ray x u v p.1 i) (ray x u v p.1 j) = 0 from
    ?_)).resolve_left (mul_ne_zero (o.nz i) (o.nz j))
  calc
    _ = (s i * wedge (x i-p.1) (u i)) * (s j * wedge (x j-p.1) (v j)) -
        (s i * wedge (x i-p.1) (v i)) * (s j * wedge (x j-p.1) (u j)) := by
          unfold ray
          rw [wedge]
          ring
    _ = wedge (x i-p.1) (x j-p.1) * wedge w t := by
      rw [← answer o i (h i),← answer o j (g j),← answer o i (g i),← answer o j (h j)]
      unfold wedge
      ring
    _ = 0 := by rw [det,mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma silent (o : Cell x z p.1 s) (e : Reply x z p u)
    (i j l : ι) (jl : j ≠ l) (hj : u j = 0) (hl : u l = 0) :
    wedge (x i-p.1) (u i) = 0 := by
  obtain ⟨w,_,h⟩ := e
  have a := syzygy (x i-p.1) (x j-p.1) (x l-p.1) w
  rw [answer o i (h i),answer o j (h j),answer o l (h l),hj,hl] at a
  have z0 (v : P) : wedge v 0 = 0 := by simp [wedge]
  simp only [z0,mul_zero,zero_mul,add_zero] at a
  exact (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (o.sep j l jl))).resolve_left (o.nz i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma no_pair {r : ℕ} {G : Curve} {b : Fin (r+1) → ι → P} {Y : Fin (r+1) → P}
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (fr : Frame G b x Y) (zero : restDim Y = 0) (du : u i = (1,0)) (dv : v i = (0,1))
    (a : ∀ t, Reply x (b t) (mark G (Y t)) u)
    (c : ∀ t, Reply x (b t) (mark G (Y t)) v) : False := by
  have gone (t : ι) : quad x u v i t = 0 := by
    apply conic_zero zero (quad_degree ..)
    intro h
    obtain ⟨reg,_,o⟩ := fr h
    exact vanishes o reg.2 (a h) (c h) i t
  obtain ⟨_,_,o⟩ := fr 0
  obtain ⟨ju,jv⟩ := frozen (o.distinct.ne ij) du dv (gone j)
  obtain ⟨lu,lv⟩ := frozen (o.distinct.ne il) du dv (gone l)
  have h := silent o (a 0) i j l jl ju lu
  have g := silent o (c 0) i j l jl jv lv
  rw [du] at h
  rw [dv] at g
  change wedge (x i-Y 0) _ = _ at h g
  simp only [wedge,mul_zero,mul_one,sub_zero,zero_sub,neg_eq_zero] at h g
  exact o.apart ij (sub_eq_zero.mp (Prod.ext g h))
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset Filter
open scoped Classical
noncomputable section
variable {ι : Type} {r d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma represented (p : Pt Limit) :
    ∃ v : Tests → P, sample (fun s => (v s).1) = p.1 ∧ sample (fun s => (v s).2) = p.2 := by
  have rep (a : Limit) : ∃ v, sample v = a := Germ.inductionOn a fun v => ⟨v,rfl⟩
  obtain ⟨v,hv⟩ := rep p.1
  obtain ⟨w,hw⟩ := rep p.2
  exact ⟨fun s => (v s,w s),hv,hw⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma prove_reply [Finite ι] (x u : Tests → ι → P) (z : ℕ → ι → P) (p : Tests → Mark ℝ)
    (on : ∀ s i, wedge (x s i-(p s).1) (z (cost s) i-(p s).1) = 0)
    (H : Derivation Base Limit Limit) (g : Guided Base (takeMark p))
    (v : ∀ i, (sampled u i).1 = H (sampled x i).1 ∧ (sampled u i).2 = H (sampled x i).2) :
    ∀ᶠ s in along, Reply (x s) (z (cost s)) (p s) (u s) := by
  obtain ⟨w,h,k⟩ := represented (H (takeMark p).1.1,H (takeMark p).1.2)
  have normal : ∀ᶠ s in along, (p s).2.1*(w s).1 + (p s).2.2*(w s).2 = 0 := by
    apply (Germ.coe_eq (g := fun _ => 0)).mp
    change (takeMark p).2.1*sample (fun s => (w s).1) +
      (takeMark p).2.2*sample (fun s => (w s).2) = 0
    rw [h,k]
    exact g.normal H
  have reply : ∀ᶠ s in along, ∀ i, wedge (u s i-w s) (z (cost s) i-(p s).1) =
      wedge (x s i-(p s).1) (w s) := by
    refine eventually_all.mpr fun i => ?_
    let y := (takeMark p).1
    let b := sampled (z ∘ cost) i
    let t : Pt Limit := (sample (fun s => (w s).1),sample (fun s => (w s).2))
    have a : H b.1 = 0 := fixed_sample (fun n => (z n i).1) H
    have c : H b.2 = 0 := fixed_sample (fun n => (z n i).2) H
    have e : wedge (sampled x i-y) (b-y) = 0 := by
      change sample (fun s => wedge (x s i-(p s).1) (z (cost s) i-(p s).1)) = 0
      exact (Germ.coe_eq (g := fun _ => 0)).mpr (Eventually.of_forall fun s => on s i)
    have m := congrArg H e
    apply Germ.coe_eq.mp
    change wedge (sampled u i-t) (b-y) = wedge (sampled x i-y) t
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,map_sub,Derivation.leibniz,
      smul_eq_mul,a,c,map_zero] at m
    simp only [wedge,Prod.fst_sub,Prod.snd_sub,t,(v i).1,(v i).2,h,k]
    change (H (sampled x i).1-H y.1)*(b.2-y.2) - (H (sampled x i).2-H y.2)*(b.1-y.1) =
      ((sampled x i).1-y.1)*H y.2 - ((sampled x i).2-y.2)*H y.1
    linear_combination m
  filter_upwards [normal,reply] with s a b
  exact ⟨w s,a,b⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma frame_motion [Finite ι] (x : Tests → ι → P) (Y : Tests → Fin r → P)
    (G : ℕ → Curve) (b : ℕ → Fin r → ι → P) (deg : ∀ n, (G n).totalDegree ≤ d)
    (fr : ∀ s, Frame (G (cost s)) (b (cost s)) (x s) (Y s)) (i : ι)
    (ind : AlgebraicIndependent Base (fun j => sample fun s => atPt (x s i) j)) (t : P) :
    ∃ u : Tests → ι → P, ∀ᶠ s in along, u s i = t ∧
      ∀ a, Reply (x s) (b (cost s) a) (mark (G (cost s)) (Y s a)) (u s) := by
  obtain ⟨H,h⟩ := assign ind (fun j => sample fun _ => atPt t j)
  choose v hv using fun j => represented (H (sampled x j).1,H (sampled x j).2)
  let u := fun s i => v i s
  have fst : ∀ᶠ s in along, (u s i).1 = t.1 :=
    (Germ.coe_eq (g := fun _ => t.1)).mp ((hv i).1.trans (h 0))
  have snd : ∀ᶠ s in along, (u s i).2 = t.2 :=
    (Germ.coe_eq (g := fun _ => t.2)).mp ((hv i).2.trans (h 1))
  refine ⟨u,Eventually.and ?_ (eventually_all.mpr ?_)⟩
  · filter_upwards [fst,snd] with s a b
    exact Prod.ext a b
  intro j
  let p := fun s => mark (G (cost s)) (Y s j)
  apply prove_reply x u (fun n => b n j) p _ H _ hv
  · intro s k
    obtain ⟨_,_,o⟩ := fr s j
    exact o.on.col k
  exact guide G deg (p := p) (fun s => ⟨(fr s j).1.1,rfl⟩)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem framed_curve [Finite ι] (r d : ℕ) (i j l : ι) (ij : i ≠ j) (il : i ≠ l)
    (jl : j ≠ l) :
    ∃ D : ℕ, ∀ G : Curve, G.totalDegree ≤ d → ∀ b : Fin (r+1) → ι → P,
      ∃ F : Curve, F ≠ 0 ∧ F.totalDegree ≤ D ∧
        ∀ x Y, Frame G b x Y → restDim Y = 0 → value F (x i) = 0 := by
  by_contra! fail
  choose G deg b h using fail
  let S := fun n => {x | ∃ Y, Frame (G n) (b n) x Y ∧ restDim Y = 0}
  have esc (n : ℕ) (F : Curve) (nf : F ≠ 0) (fd : F.totalDegree ≤ n) :
      ∃ x ∈ S n, value F (x i) ≠ 0 := by
    obtain ⟨x,Y,fr,eq,w⟩ := h n F nf fd
    exact ⟨x,⟨Y,fr,eq⟩,w⟩
  obtain ⟨x,hx,g⟩ := generic S (fun x => atPt (x i)) esc
  change ∀ s, ∃ Y, Frame (G (cost s)) (b (cost s)) (x s) Y ∧ restDim Y = 0 at hx
  choose Y fr eq using hx
  obtain ⟨u,hu⟩ := frame_motion x Y G b deg fr i g (1,0)
  obtain ⟨v,hv⟩ := frame_motion x Y G b deg fr i g (0,1)
  obtain ⟨s,⟨a,e⟩,c,f⟩ := (hu.and hv).exists
  exact no_pair i j l ij il jl (fr s) (eq s) a c e f
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
variable {ι I J : Type} {A : Finset P} {S : Finset I} {anchors : J → ι → P}
  {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ} {n K k : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma remove_first {J : Type} {d : ℕ} {anchors : J → ι → P}
    (o : Table A S x z y s) (an : A.card ≤ n) (i : ι)
    (dS : n^2 ≤ K*S.card) {X : Finset P} (av : avoids X n (4*K) d)
    (mx : ∀ a ∈ S, x a i ∈ X)
    (F : Curve) (nf : F ≠ 0) (sf : F.totalDegree ≤ d)
    (ch : ∀ w, stuck anchors i w → value F (w i) = 0) :
    ∃ T ⊆ S, n^2 ≤ (2*K)*T.card ∧ ∀ a ∈ T, ¬ stuck anchors i (x a) := by
  let keep := fun a => ¬ stuck anchors i (x a)
  refine ⟨S.filter keep,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  apply survive z keep ((o.zn i).trans an) dS
  intro w _
  have h (a : I) (ha : a ∈ (sectionAt S z w).filter (fun a => ¬ keep a)) :
      a ∈ S ∧ z a = w ∧ stuck anchors i (x a) := by
    obtain ⟨h,g⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2,not_not.mp g⟩
  refine av.few (by omega) F nf sf (fun a => x a i) ?_
    (fun a ha => mx a (h a ha).1) (fun a ha => ch _ (h a ha).2.2)
  intro a ha b hb e
  obtain ⟨as',az,_⟩ := h a ha
  obtain ⟨bs,bz,_⟩ := h b hb
  exact o.pair a as' b bs (o.sameX a as' b bs i e) (az.trans bz.symm)
variable [Fintype ι]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pivot_row (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι)
    {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) (w : ι → P) :
    ∃ r t : ι, r ≠ t ∧ ∃ f : ℝ, f ≠ 0 ∧
      2*K * ((sectionAt S x w).filter fun a => ¬ s a r = f * s a t).card ≤ n := by
  let T := sectionAt S x w
  have sub : T ⊆ S := fun _ h => (row_mem.mp h).1
  have same : ∀ a ∈ T, x a = w := fun _ h => (row_mem.mp h).2
  by_cases tiny : 2*K*T.card ≤ n
  · exact ⟨i,j,ij,1,one_ne_zero,(Nat.mul_le_mul_left _ (card_filter_le ..)).trans tiny⟩
  have piv : determines T y := by
    intro F hF vant
    by_contra nz
    exact tiny (av.few le_rfl F nz hF y (section_inj o w)
      (fun _ ha => my _ (sub ha)) vant)
  have ne : T.Nonempty := by
    by_contra! e
    simp [e] at tiny
  obtain ⟨a,ha⟩ := ne
  have hwa := same a ha
  have room : Room w := by
    rw [← hwa]
    exact room_of_cap cap m hk (o.cell a (sub ha)).distinct (o.mx a (sub ha))
  obtain ⟨r,t,rt,f,nf,Q,nq,qd,holds⟩ :=
    row_theorem ⟨a,ha⟩ room piv same (fun b hb => pre b (sub hb))
      (fun b hb => o.cell b (sub hb)) i j l ij il jl (hwa ▸ ok a (sub ha))
  refine ⟨r,t,rt,f,nf,?_⟩
  apply av.few le_rfl Q nq (qd.trans (by omega)) y
    ((section_inj o w).mono (coe_subset.mpr (filter_subset ..)))
  · exact fun a ha => my a (sub (mem_filter.mp ha).1)
  intro b hb
  exact not_ne_iff.mp fun e => (mem_filter.mp hb).2 (holds b (mem_filter.mp hb).1 e)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pivot_rows (o : Table A S x z y s) (cap : Capped A k) (hk : 0 < k)
    (m : k+3 ≤ Fintype.card ι) (hn : 0 < n) (an : A.card ≤ n)
    (dense : n^2 ≤ K * S.card) {Y : Finset P} (av : avoids Y n (2*K) 6)
    (my : ∀ a ∈ S, y a ∈ Y)
    (pre : ∀ a ∈ S, prepared x z anchors a)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (ok : ∀ a ∈ S, ¬ stuck anchors i (x a)) :
    ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ (2*K) * Fintype.card (ι × ι) * T.card ∧
      ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  choose r t rt f nf hit using pivot_row o cap hk m av my pre i j l ij il jl ok
  let keep := fun a => s a (r (x a)) = f (x a) * s a (t (x a))
  have ds : n^2 ≤ 2*K * (S.filter keep).card := by
    apply survive x keep ((o.xn i).trans an) dense
    intro w _
    apply le_trans _ (hit w)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro a ha
    obtain ⟨h,fail⟩ := mem_filter.mp ha
    have e : x a = w := (row_mem.mp h).2
    exact mem_filter.mpr ⟨h,by simpa only [keep,e] using fail⟩
  obtain ⟨⟨u,v⟩,T,ts,mass,h⟩ :=
    color (fun a => (r (x a),t (x a))) hn ds
  obtain ⟨a,ha⟩ := dense_nonempty hn mass
  have diff : u ≠ v := by
    have e := h a ha
    rw [← show r (x a) = u from congrArg Prod.fst e,← show t (x a) = v from congrArg Prod.snd e]
    exact rt _
  refine ⟨u,v,diff,T,ts.trans (filter_subset ..),mass,f,nf,?_⟩
  intro b hb
  obtain ⟨eu,ev⟩ := Prod.mk.inj (h b hb)
  rw [← eu,← ev]
  exact (mem_filter.mp (ts hb)).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_ratio (ι : Type) [Fintype ι] (hk : 0 < k) (m : k+3 ≤ Fintype.card ι)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (C : ℕ) (hc : 0 < C) :
    ∃ D L B : ℕ, 0 < L ∧ 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      0 < n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L D →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → n^2 ≤ C * S.card →
      ∃ r t : ι, r ≠ t ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧
        ∃ f : (ι → P) → ℝ, (∀ w, f w ≠ 0) ∧ ∀ a ∈ T, s a r = f (x a) * s a t := by
  obtain ⟨M,select⟩ := prepare ι
  obtain ⟨d,exception⟩ := exceptional_curve (Fin M) i
  have pos := budget_pos M C hc
  have pc : 0 < Fintype.card ι := by omega
  refine ⟨max 6 d,4*budget M C,rowCost ι M C,by positivity,?_,?_⟩
  · rw [rowCost,Fintype.card_prod]
    positivity
  intro I n A S x z y s hn an cap X Y av ay mx my o ds
  obtain ⟨R,rs,dr,g,pre⟩ := select hn x z ds ((o.xn i).trans an) ((o.zn i).trans an)
    o.pair (fun a ha => (o.cell a ha).on.perspective)
  obtain ⟨F,nf,sf,van⟩ := exception g
  obtain ⟨T,tr,dt,ok⟩ := remove_first (anchors := g) (o.sub rs) an i dr av (fun _ h => mx _ (rs h)) F nf
    (sf.trans (le_max_right ..)) van
  have dbl : 2 * (2 * budget M C) = 4 * budget M C := by ring
  obtain ⟨r,t,rt,U,ut,du,f,nf',eq⟩ :=
    pivot_rows (o.sub (tr.trans rs)) cap hk m hn an dt
      (by rw [dbl]; exact ay : avoids Y n (2*(2*budget M C)) 6)
      (fun _ h => my _ (rs (tr h)))
      (fun _ h => pre _ (tr h)) i j l ij il jl ok
  rw [dbl] at du
  exact ⟨r,t,rt,U,ut.trans (tr.trans rs),du,f,nf',eq⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem local_sparse (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d L N : ℕ, 0 < L ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → ∀ {X Y : Finset P}, avoids X n L d →
      avoids Y n L 6 → (∀ a ∈ S, x a i ∈ X) → (∀ a ∈ S, y a ∈ Y) →
      Table A S x z y s → K*S.card < n^2 := by
  obtain ⟨d,L,B,lp,bp,force⟩ := local_ratio ι hk m i j l ij il jl K hK
  have cp : 0 < colCost B * 3 := by unfold colCost; positivity
  obtain ⟨M,small⟩ := Spatial.agreement_sparse k (colCost B * 3) hk cp
  refine ⟨d,L,M + colCost B * k + 1,lp,?_⟩
  intro I n A S x z y s hn an cap X Y ax ay mx my o
  have h : 0 < n := by omega
  by_contra! dense
  obtain ⟨i,j,ij,T,ts,dt,f,_,eq⟩ := force h an cap ax ay mx my o dense
  obtain ⟨U,ut,du,g,gg⟩ :=
    paired_ratios (o.sub ts) h an cap (by omega) dt i j ij f eq
  obtain ⟨u,v,nu,nv,bound⟩ :=
    separate (o.sub (ut.trans ts)) h du i j ij f g (fun a ha => eq a (ut ha)) gg
  exact bound.not_gt (small n (by omega) A an cap u v (fun p _ => nu p) (fun p _ => nv p))
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset MvPolynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma drops {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := by
  have hstep (m : Fin 2 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv i F).support) :
      m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    have hm' := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hm'
    have hmF : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (fun hzero => hm' (by rw [hzero, zero_mul]))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    exact hsum ▸ MvPolynomial.le_totalDegree hmF
  obtain ⟨m, hm⟩ : (MvPolynomial.pderiv i F).support.Nonempty := by simpa using h
  have hpos := hstep m hm
  have hd : (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro n hn
    have hbound := hstep n hn
    omega
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma has_partial {F : Curve} {p : P} (ne : F ≠ 0) (h : value F p = 0) :
    ∃ i : Fin 2, pderiv i F ≠ 0 := by
  by_contra! no
  have c : F = C (F.coeff 0) := by
    ext m
    rw [coeff_C]
    split
    · next e => rw [e]
    next e =>
      obtain ⟨i,hi⟩ : ∃ i, 1 ≤ m i := by
        by_contra! hm
        apply e
        ext i
        have := hm i
        simp
        omega
      let n := m - Finsupp.single i 1
      have mn : n + Finsupp.single i 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      have f := coeff_pderiv (i := i) F n
      rw [no,MvPolynomial.coeff_zero,mn] at f
      exact (mul_eq_zero.mp f.symm).resolve_right (by positivity)
  unfold value at h
  rw [c,eval_C] at h
  exact ne (c.trans (by rw [h,map_zero]))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem regularize {α : Type*} (f : α → P) (d : ℕ) {F : Curve} {S : Finset α}
    (ne : F ≠ 0) (deg : F.totalDegree ≤ d) (h : ∀ a ∈ S, value F (f a) = 0) :
    ∃ G : Curve, G.totalDegree ≤ d ∧ ∃ T ⊆ S, S.card ≤ 2^d*T.card ∧
      ∀ a ∈ T, Regular G (f a) := by
  induction d generalizing F S with
  | zero =>
    refine ⟨F,deg,S,Subset.rfl,by simp,?_⟩
    intro a ha
    obtain ⟨i,hi⟩ := has_partial ne (h a ha)
    have := drops i hi
    omega
  | succ d ih =>
    let T := S.filter fun a => Regular F (f a)
    by_cases enough : S.card ≤ 2*T.card
    · have one : 1 ≤ (2:ℕ)^d := Nat.one_le_pow d 2 (by decide)
      refine ⟨F,deg,T,filter_subset ..,enough.trans (Nat.mul_le_mul_right _ ?_),
        fun a ha => (mem_filter.mp ha).2⟩
      rw [pow_succ]
      omega
    let U := S.filter fun a => ¬Regular F (f a)
    have ut : T.card + U.card = S.card := card_filter_add_card_filter_not _
    have us : U ⊆ S := filter_subset ..
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨i,hi⟩ := has_partial ne (h a (us ha))
    have lo := drops i hi
    obtain ⟨G,hg,V,vs,vb,hv⟩ := ih hi (S := U) (by omega) (by
      intro b hb
      have r : (mark F (f b)).2 = 0 := by
        by_contra w
        exact (mem_filter.mp hb).2 ⟨h b (us hb),w⟩
      have g := Prod.mk_eq_zero.mp r
      fin_cases i
      · exact g.1
      exact g.2)
    refine ⟨G,by omega,V,vs.trans us,?_,hv⟩
    rw [pow_succ,mul_comm _ 2,mul_assoc]
    omega
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
variable {I X : Type} {S : Finset I} {f : I → X} {n B K L d : ℕ}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma lift_fibers {T : Finset X} (heavy : ∀ b ∈ T, n ≤ B * (sectionAt S f b).card) :
    ∃ U ⊆ S, T.card*n ≤ B * U.card ∧ ∀ a ∈ U, f a ∈ T := by
  refine ⟨S.filter fun a => f a ∈ T,filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  rw [← sum_card_fiberwise_eq_card_filter,mul_sum]
  simpa only [sum_const,smul_eq_mul,sectionAt] using sum_le_sum heavy
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma keep_heavy (f : I → X) {A : Finset X} (an : A.card ≤ n) (mem : ∀ a ∈ S, f a ∈ A)
    (mass : n^2 ≤ K*S.card) : ∃ Z : Finset X, ∃ U ⊆ S, n^2 ≤ 2*K*U.card ∧
      (∀ b ∈ Z, n ≤ 2*K*(sectionAt S f b).card) ∧ ∀ a ∈ U, f a ∈ Z := by
  have few : (S.image f).card ≤ n := (card_le_card (image_subset_iff.mpr mem)).trans an
  let keep := fun a => n ≤ 2*K*(sectionAt S f (f a)).card
  refine ⟨(S.filter keep).image f,S.filter keep,filter_subset ..,survive f keep few mass ?_,
    ?_,fun _ h => mem_image_of_mem _ h⟩
  · intro b _
    by_cases low : 2*K*(sectionAt S f b).card ≤ n
    · exact (Nat.mul_le_mul_left _ (card_filter_le ..)).trans low
    have e : ((sectionAt S f b).filter fun a => ¬keep a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨h,no⟩ := mem_filter.mp ha
      apply no
      unfold keep
      rw [(mem_filter.mp h).2]
      omega
    simp [e]
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact (mem_filter.mp ha).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def Held (S : Finset I) (p : I → P) (n B d : ℕ) :=
  ∃ G : Curve, G.totalDegree ≤ d ∧ ∃ T ⊆ S, n^2 ≤ B*T.card ∧ ∀ a ∈ T, Regular G (p a)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma Held.enlarge {p : I → P} {B' d' : ℕ} (h : Held S p n B d) (bb : B ≤ B') (dd : d ≤ d') :
    Held S p n B' d' := by
  obtain ⟨G,gd,T,ts,mass,reg⟩ := h
  exact ⟨G,gd.trans dd,T,ts,mass.trans (Nat.mul_le_mul_right _ bb),reg⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma held_of_fail {p : I → P} {Z : Finset P}
    (heavy : ∀ b ∈ Z, n ≤ B * (sectionAt S p b).card) (no : ¬ avoids Z n L d) :
    Held S p n (L*B*2^d) d := by
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,fd,many⟩ := no
  let T := Z.filter fun b => value F b = 0
  obtain ⟨U,us,u,inU⟩ := lift_fibers (T := T) (fun _ e => heavy _ (mem_filter.mp e).1)
  obtain ⟨G,gd,V,vu,v,reg⟩ := regularize p d nf fd (S := U)
    (fun _ h => (mem_filter.mp (inU _ h)).2)
  refine ⟨G,gd,V,vu.trans us,?_,reg⟩
  calc
    n^2 = n*n := by ring
    _ ≤ L*T.card*n := Nat.mul_le_mul_right _ many.le
    _ = L*(T.card*n) := by ring
    _ ≤ L*(B*(2^d*V.card)) := Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _ v))
    _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem endpoint_or_pivot (ι : Type) [Fintype ι] (k K : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hK : 0 < K) (m : k+3 ≤ Fintype.card ι) :
    ∃ d B N : ℕ, 0 < B ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → Table A S x z y s → n^2 ≤ K*S.card →
      Held S (fun a => x a i) n B d ∨ Held S y n B 6 := by
  obtain ⟨d,L,N,lp,few⟩ := local_sparse ι k (2*(2*K)) i j l ij il jl hk (by omega) m
  refine ⟨d,max (L*(2*K)*2^d) (L*(2*(2*K))*2^6),N,lt_max_of_lt_left (by positivity),?_⟩
  intro I n A S x z y s hn an cap o mass
  let p := fun a => x a i
  obtain ⟨X,U,us,du,hx,mx⟩ := keep_heavy p an (fun _ h => o.mx _ h i) mass
  by_cases ax : avoids X n L d
  · obtain ⟨Y,V,vu,dv,hy,my⟩ := keep_heavy y an (o.sub us).my du
    have ay : ¬ avoids Y n L 6 := fun e =>
      dv.not_gt (few hn an cap ax e (fun _ h => mx _ (vu h)) my (o.sub (vu.trans us)))
    obtain ⟨G,gd,T,tu,dt,reg⟩ := (held_of_fail hy ay).enlarge (le_max_right
      (L*(2*K)*2^d) _) le_rfl
    exact Or.inr ⟨G,gd,T,tu.trans us,dt,reg⟩
  exact Or.inl ((held_of_fail hx ax).enlarge (le_max_left ..) le_rfl)
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem endpoint (ι : Type) [Fintype ι] (k C : ℕ)
    (i j l : ι) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (hk : 0 < k) (hc : 0 < C) (m : k+3 ≤ Fintype.card ι) :
    ∃ D B K N : ℕ, 0 < B ∧ 0 < K ∧ ∀ {I : Type} {n : ℕ} {A : Finset P} {S : Finset I}
      {x z : I → ι → P} {y : I → P} {s : I → ι → ℝ},
      N ≤ n → A.card ≤ n → Capped A k → avoids A n K 3 → Table A S x z y s →
      n^2 ≤ C*S.card → Held S (fun a => x a i) n B D := by
  obtain ⟨d,B,N,bp,either⟩ := endpoint_or_pivot ι k C i j l ij il jl hk hc m
  obtain ⟨D,uniform⟩ := framed_curve dimQ 6 i j l ij il jl
  let R := price B (dimQ+1)
  have rp : 0 < R := price_pos _ bp
  refine ⟨max d D,max B (R*2^D),2*R,N+1,bp.trans_le (le_max_left ..),by omega,?_⟩
  intro I n A S x z y s hn an cap av o mass
  rcases either (by omega : N ≤ n) an cap o mass with h|⟨G,gd,T,ts,dt,reg⟩
  · exact h.enlarge (le_max_left ..) (le_max_left ..)
  obtain ⟨b,Y,U,ut,du,frame⟩ := choose_pivots (o.sub ts) i an (by omega) dt G reg (dimQ+1) av
  obtain ⟨F,nf,fd,van⟩ := uniform G gd b
  have all (a : I) (ha : a ∈ U) : value F (x a i) = 0 := by
    obtain ⟨fr,rank⟩ := frame a ha
    exact van _ _ fr (by omega)
  obtain ⟨H,hd,V,vu,dv,good⟩ := regularize (fun a => x a i) D nf fd all
  refine ⟨H,hd.trans (le_max_right ..),V,vu.trans (ut.trans ts),?_,good⟩
  calc
    _ ≤ R*(2^D*V.card) := du.trans (Nat.mul_le_mul_left _ dv)
    _ = R*2^D*V.card := (mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
open Energy (Aligned Key lineOf transfer slots slot_some slot_none Planar)
variable {A : Finset P} {L : Latin} {k m : ℕ} {F : Finset Key} {S : Finset Triple}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma choose_slots (h : F.card = m) :
    ∃ f : Fin (m+1) → Option Key, f 0 = none ∧ Function.Injective f ∧ ∀ i, f i ∈ slots F := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ ↥F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h.ge)
  let g := fun i => some (e i).val
  let f := push none g
  refine ⟨f,rfl,?_,?_⟩
  · intro i j h
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · simp only [f,push_head,push_tail,g,reduceCtorEq] at h
    · simp only [f,push_head,push_tail,g,reduceCtorEq] at h
    simp only [f,push_tail,g,Option.some.injEq] at h
    exact congrArg Fin.succ (e.injective (Subtype.ext h))
  intro i
  cases i using Fin.cases with
  | zero => exact slot_none _
  | succ i => rw [show f i.succ = g i from push_tail ..]; exact slot_some (e i).property
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma distinct_fan {x y z : P} (a : x ≠ y) (b : z ≠ y)
    (e : line[ℝ,x,y] ≠ line[ℝ,z,y]) : wedge (x-y) (z-y) ≠ 0 := by
  intro h
  have w : wedge (x-z) (y-z) = 0 := by
    simp only [wedge,Prod.fst_sub,Prod.snd_sub] at h ⊢
    linear_combination -h
  obtain ⟨t,ht⟩ := det_line a w
  have hz : z ∈ line[ℝ,x,y] := ht.symm ▸ affine_mem x y t
  exact e (affineSpan_pair_eq_of_mem_of_mem_of_ne hz (right_mem_affineSpan_pair ..) b).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma aligned_table (h : Planar A k L) (p : Aligned L S F) (n : F.card = m) :
    ∃ (x z : Triple → Fin (m+1) → P) (y : Triple → P) (s : Triple → Fin (m+1) → ℝ),
      Table A S x z y s ∧ ∀ t, x t 0 = t.1 := by
  obtain ⟨f,zero,inj,mem⟩ := choose_slots n
  let row := fun (t : Triple) i => transfer L (f i) t
  let x := fun t i => (row t i).1
  let y := fun (t : Triple) => t.2.1
  let z := fun t i => (row t i).2.2
  have base (t : Triple) : row t 0 = t := by simp only [row,zero,transfer]
  have mid (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) : (row t i).2.1 = y t := by
    unfold row
    cases e : f i with
    | none => rfl
    | some u =>
      have hu : u ∈ F := by simpa [e,slots] using mem i
      exact (L.dest_spec (p.usable _ ht _ hu)).2.2.1.symm
  have data (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) :
      x t i ∈ A ∧ z t i ∈ A ∧ y t ∈ A ∧ x t i ≠ y t ∧ z t i ≠ y t ∧
      y t ∈ line[ℝ,z t i,x t i] := by
    have r : (x t i,y t,z t i) ∈ L.T := by
      rw [← mid t ht i]
      exact p.valid (mem i) ht
    obtain ⟨a,b,c⟩ := valid_all h r
    have d := (h.valid _ r).1
    have neq : z t i ≠ x t i := d.ne (show (2:Fin 3) ≠ 0 by decide)
    have eq : line[ℝ,z t i,x t i] = line[ℝ,x t i,y t] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (h.col _ r) (left_mem_affineSpan_pair ..) neq
    exact ⟨a,c,b,d.ne (show (0:Fin 3) ≠ 1 by decide),d.ne (show (2:Fin 3) ≠ 1 by decide),
      by rw [eq]; exact right_mem_affineSpan_pair ..⟩
  have coef (t : Triple) (ht : t ∈ S) (i : Fin (m+1)) :
      ∃ s : ℝ, s ≠ 0 ∧ 1-s ≠ 0 ∧ x t i-y t = (1-s) • (x t i-z t i) ∧
        z t i-y t = (-s) • (x t i-z t i) := by
    obtain ⟨_,_,_,a,b,c⟩ := data t ht i
    exact coefficient a b c
  choose! s hs using coef
  have both (t : Triple) (ht : t ∈ S) (u : Triple) (hu : u ∈ S) (i : Fin (m+1)) :
      (x t i = x u i ↔ t.1 = u.1) ∧ (z t i = z u i ↔ t.2.2 = u.2.2) := by
    unfold x z row
    cases e : f i with
    | none => exact ⟨Iff.rfl,Iff.rfl⟩
    | some a =>
      have ha : a ∈ F := by simpa [e,slots] using mem i
      obtain ⟨a,_,c⟩ := L.aligned (p.usable _ ht _ ha) (p.usable _ hu _ ha)
      exact ⟨a,c⟩
  refine ⟨x,z,y,s,⟨fun t h i => (data t h i).1,fun t h i => (data t h i).2.1,
    fun t h => (data t h 0).2.2.1,?_,?_,?_,?_,?_⟩,fun t => congrArg Prod.fst (base t)⟩
  · intro t ht
    refine ⟨fun i => (hs _ ht i).2.2,fun i => (hs _ ht i).1,fun i => (hs _ ht i).2.1,?_⟩
    intro i j ij
    apply distinct_fan (data t ht i).2.2.2.1 (data t ht j).2.2.2.1
    intro eq
    apply ij
    apply inj
    apply p.distinct ht (mem i) (mem j)
    change lineOf (row t i) = lineOf (row t j)
    rw [lineOf,lineOf,mid t ht i,mid t ht j]
    exact eq
  · intro t ht u hu i e
    exact funext fun j => (both t ht u hu j).1.mpr ((both t ht u hu i).1.mp e)
  · intro t ht u hu i e
    exact funext fun j => (both t ht u hu j).2.mpr ((both t ht u hu i).2.mp e)
  · intro t ht u hu ex ez
    have a := (both t ht u hu 0).1.mp (congrFun ex 0)
    have b := (both t ht u hu 0).2.mp (congrFun ez 0)
    exact Prod.ext a (Prod.ext (L.xz _ _ _ _ (a ▸ b ▸ (show (t.1,t.2.1,t.2.2) ∈ L.T
      from p.sub ht)) (p.sub hu)) b)
  intro t ht u hu ex ey
  have a := (both t ht u hu 0).1.mp (congrFun ex 0)
  change t.2.1 = u.2.1 at ey
  exact Prod.ext a (Prod.ext ey (L.xy _ _ _ _ (a ▸ ey ▸ (show (t.1,t.2.1,t.2.2) ∈ L.T
    from p.sub ht)) (p.sub hu)))
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset
open scoped Classical
noncomputable section
open Energy (Planar Key Aligned choices lineOf)
open LatinTable
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def fiberAt (S : Finset Diagram) (t : Triple) := S.filter fun a => a.base = t
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def anchorAt (S : Finset Diagram) (t : Triple) := (fiberAt S t).image Diagram.anchor
variable {A : Finset P} {k C : ℕ} {L : Latin} {S : Finset Diagram}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma anchored (g : ∀ a ∈ S, Fits L a) (t : Triple) : anchorAt S t ⊆ choices L t := by
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨hs,rfl⟩ := mem_filter.mp ha
  have h := g _ hs
  have m {x y z : P} (e : (x,y,z) ∈ L.T) : x ∈ L.A ∧ y ∈ L.B ∧ z ∈ L.C := by
    simpa only [mem_product] using L.sub e
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(m h.near₂).1,mem_product.mpr
    ⟨(m h.far₂).1,(m h.near₃).2.1⟩⟩,a.hit,h.move⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma anchor_size (g : ∀ a ∈ S, Fits L a) (t : Triple) :
    (anchorAt S t).card = (fiberAt S t).card := by
  apply card_image_of_injOn
  intro a ha b hb e
  obtain ⟨sa,ea⟩ := mem_filter.mp ha
  obtain ⟨sb,eb⟩ := mem_filter.mp hb
  exact (g a sa).reconstruct (g b sb) (ea.trans eb.symm) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma sums_to (g : ∀ a ∈ S, Fits L a) :
    ∑ t ∈ L.T, (anchorAt S t).card = S.card := by
  simp only [anchor_size g,fiberAt]
  exact (card_eq_sum_card_fiberwise (f := Diagram.base) (fun _ h => (g _ h).near₀)).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma lift_bases {U : Finset Triple} {B : ℕ} (heavy : ∀ t ∈ U, A.card^3 ≤ 2*C*(fiberAt S t).card)
    (mass : A.card^2 ≤ B*U.card) :
    A.card^5 ≤ B*(2*C)*(S.filter fun a => a.base ∈ U).card := by
  have h : U.card*A.card^3 ≤ 2*C*(S.filter fun a => a.base ∈ U).card := by
    rw [← sum_card_fiberwise_eq_card_filter,mul_sum]
    simpa only [sum_const,smul_eq_mul,fiberAt] using sum_le_sum heavy
  calc
    _ = A.card^2 * A.card^3 := by ring
    _ ≤ B*U.card*A.card^3 := Nat.mul_le_mul_right _ mass
    _ = B*(U.card*A.card^3) := mul_assoc ..
    _ ≤ _ := (Nat.mul_le_mul_left _ h).trans_eq (mul_assoc ..).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem rich_bases (k m C : ℕ) (cp : 0 < C) :
    ∃ E N : ℕ, 0 < E ∧ ∀ {A : Finset P} {L : Latin} {S : Finset Diagram},
      N ≤ A.card → Planar A k L → (∀ a ∈ S, Fits L a) → A.card^5 ≤ C*S.card →
      ∃ (R : Finset Triple) (F : Finset Key), F.card = m ∧ A.card^2 ≤ E*R.card ∧
        Aligned L R F ∧ ∀ t ∈ R, A.card^3 ≤ 2*C*(fiberAt S t).card := by
  let δ := (C:ℝ)⁻¹
  have cp' : 0 < (C:ℝ) := by exact_mod_cast cp
  have dp : 0 < δ := inv_pos.mpr cp'
  obtain ⟨E,ep,lower⟩ := reciprocal_budget (δ/2*(δ/4)^m) (by positivity)
  obtain ⟨N,hn⟩ := exists_nat_ge ((m:ℝ)*k/(δ/4))
  refine ⟨E,N+1,ep,?_⟩
  intro A L S sz h g mass
  have size : (m:ℝ)*k ≤ δ/4*A.card := by
    rw [mul_comm (δ/4)]
    exact (div_le_iff₀ (by positivity)).mp (hn.trans (Nat.cast_le.mpr (by omega)))
  have ht : L.T.card ≤ A.card^2 := by
    rw [sq]
    exact L.size.trans (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have ha : L.anchors.card ≤ A.card^3 := by
    rw [anchors,card_product,card_product,show A.card^3 = A.card * (A.card * A.card) by ring]
    exact Nat.mul_le_mul (card_le_card h.rows)
      (Nat.mul_le_mul (card_le_card h.rows) (card_le_card h.cols))
  have many : δ * (A.card : ℝ)^5 ≤ ↑(∑ t ∈ L.T, (anchorAt S t).card) := by
    rw [sums_to g]
    exact (inv_mul_le_iff₀ cp').mpr (by exact_mod_cast mass)
  obtain ⟨R,rt,hr,F,hF,good⟩ := Transfer.choose_many L.T L.anchors (anchorAt S)
    lineOf (fun u t => lineOf (L.dest u t)) m A.card k (by omega) dp ht ha
    (fun t _ => (anchored g t).trans (filter_subset ..)) many
    (fun t _ q => (card_le_card (filter_subset_filter _ (anchored g t))).trans (h.collision t q)) size
  refine ⟨R,F,hF,lower _ _ hr,⟨rt,
    fun t ht u hu => (mem_filter.mp (anchored g t ((good t ht).2.1 u hu).1)).2,
    fun t ht u hu => ((good t ht).2.1 u hu).2,fun t ht => (good t ht).2.2⟩,?_⟩
  intro t ht
  have a := (good t ht).1
  rw [anchor_size g,div_mul_eq_mul_div,div_le_iff₀ (by positivity),inv_mul_le_iff₀ cp'] at a
  have e : (A.card : ℝ)^3 ≤ 2*C*(fiberAt S t).card := a.trans_eq (by ring)
  exact_mod_cast e
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Web
open Motion Finset LatinTable
open scoped Classical
noncomputable section
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem first_endpoint {k : ℕ} (hk : 0 < k) : First k := by
  intro C cp
  obtain ⟨E,M,ep,bases⟩ := rich_bases k (k+2) C cp
  let i : Fin (k+3) := 0
  let j : Fin (k+3) := ⟨1,by omega⟩
  let l : Fin (k+3) := ⟨2,by omega⟩
  obtain ⟨D,B,K,N,bp,kp,finish⟩ := endpoint (Fin (k+3)) k E i j l
    (fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val e))
    (fun e => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val e))
    (fun e => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val e)) hk ep (by simp)
  refine ⟨D,B*(2*C),K,max M N,by positivity,kp,?_⟩
  intro A L S big planar av g mass
  obtain ⟨R,F,hF,dR,p,rich⟩ := bases ((le_max_left ..).trans big) planar g mass
  obtain ⟨x,z,y,s,o,base⟩ := aligned_table planar p hF
  obtain ⟨G,gd,U,ur,dU,reg⟩ := finish ((le_max_right ..).trans big) le_rfl
    (capped_of_green planar.cap) av o dR
  exact ⟨G,gd,S.filter fun a => a.base ∈ U,filter_subset ..,
    lift_bases (fun _ ht => rich _ (ur ht)) dU,fun a ha => by
      have e := reg a.base (mem_filter.mp ha).2
      change Regular G (x a.base 0) at e
      rw [base] at e
      exact e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma energy_le_cubes {X Y Z : Type} (L : LatinTable X Y Z) : L.energy ≤ L.cubes.card := by
  rw [L.cubes_eq_sum]
  have h (q : Rows X) : L.weight q ≤ (L.witnesses q).card := by
    apply card_le_card
    intro b hb
    obtain ⟨hm,_,h₁,h₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm,(mem_filter.mp h₁).2.2,(mem_filter.mp h₂).2.2⟩
  unfold LatinTable.energy
  refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum fun q _ => ?_)
  rw [sq]
  exact Nat.mul_le_mul (h q) ((Nat.sub_le _ _).trans (h q))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem high_cubic (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset P) (L : Latin), N ≤ A.card →
      Energy.Planar A k L → δ*(A.card:ℝ)^5 ≤ L.energy →
      ∃ T ⊆ A, c * A.card ≤ T.card ∧ Green69.OnCubic T := by
  obtain ⟨C,ch⟩ := exists_nat_gt δ⁻¹
  have pos : 0 < (C:ℝ) := (inv_pos.mpr hd).trans ch
  have q : (1:ℝ) ≤ C*δ := by rw [← div_le_iff₀ hd,one_div]; exact ch.le
  obtain ⟨K,N,kp,few⟩ := cubes_sparse (first_endpoint hk) C (by exact_mod_cast pos)
  have kpos : 0 < (K:ℝ) := by exact_mod_cast kp
  refine ⟨(K:ℝ)⁻¹,inv_pos.mpr kpos,N,?_⟩
  intro A L big planar many
  obtain ⟨S,cs,good⟩ := diagrams_of_cubes L
  have ds : (A.card:ℝ)^5 ≤ C*S.card := calc
    _ ≤ C*δ*(A.card:ℝ)^5 := le_mul_of_one_le_left (by positivity) q
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (many.trans (Nat.cast_le.mpr ((energy_le_cubes L).trans cs))) pos.le
  have no : ¬ avoids A A.card K 3 := fun av =>
    (few big planar av good).not_ge (by exact_mod_cast ds)
  unfold avoids at no
  push Not at no
  obtain ⟨F,nf,fd,h⟩ := no
  exact ⟨A.filter fun p => value F p = 0,filter_subset ..,
    (inv_mul_le_iff₀ kpos).mpr (by exact_mod_cast h.le),F,nf,fd,fun _ e => (mem_filter.mp e).2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem r5_high : OMA.R_Green69_green_69_R5.H3 := by
  intro k hk γ c₃ c₄ η _ _ _ hη
  obtain ⟨c,hc,N,finish⟩ := high_cubic k (by omega) η hη
  refine ⟨c,hc,N,?_⟩
  intro A X Y Z T hn cap x y z xy xz yz sub _ col f g j
  dsimp only
  intro _ _ energy _
  let L : Latin := ⟨X,Y,Z,T,sub,f,g,j⟩
  refine finish A L hn ⟨cap,x,y,z,xy,xz,yz,col⟩ ?_
  unfold LatinTable.energy weight transitions link rows
  dsimp only [L]
  convert energy using 1
  congr! 20
end
end OrchardRoots.Web
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section
variable {A : Finset P} {k C d : ℕ} {L : Latin} {F : Curve}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma bad_guided {L : Latin} {T : Finset Triple} {H : Curve}
    (cap : Capped A k) (mem : Belongs A L) (col : straight L)
    (sub : T ⊆ L.T) (good : ∀ a ∈ T, Regular F a.1 ∧ Regular H a.2.2)
    (bad : ∀ a ∈ T, ¬proper F (X 0) H a) : T.card ≤ 6*k*A.card := by
  let N := A.card*(2*k)
  have rt : 6*k*A.card = N+(N+N) := by unfold N;ring
  rw [rt]
  apply two_cases (fun a => badSlope (mark F a.1) (mark (X 0) a.2.1))
  · intro S st fail
    refine bad_pairs cap Prod.fst (fun t => t.2.1) ?_ (fun _ ha => (good _ (st ha)).1) fail ?_
    · intro a ha
      have m := mem (sub (st ha))
      exact ⟨m.1,m.2.1⟩
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
    change p=p' at e
    change q=q' at h
    subst p' q'
    rw [L.xy _ _ _ _ (sub (st ha)) (sub (st hb))]
  intro S st ok
  apply two_cases (fun a => badSlope (mark (X 0) a.2.1) (mark H a.2.2))
  · intro U us fail
    refine (count_groups (S := U) (fun t => t.2.1) A.card k ?_ ?_).trans
      (Nat.mul_le_mul_left _ (by omega))
    · exact card_le_card (image_subset_iff.mpr fun _ h => (mem (sub (st (us h)))).2.1)
    intro a _ V vu e
    refine (card_le_card_of_injOn (fun t : Triple => t.2.2) ?_ ?_).trans
      (Spatial.vertical_bound cap a.2.1.1)
    · intro u hu
      refine mem_filter.mpr ⟨(mem (sub (st (us (vu hu))))).2.2,?_⟩
      rw [← e u hu]
      rcases fail u (vu hu) with g|g
      · exact g.symm
      simp only [pitch,mark,value,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),
        map_one,map_zero,one_mul,zero_mul,add_zero] at g
      exact sub_eq_zero.mp g
    rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb g
    have h : q=q' := (e _ ha).trans (e _ hb).symm
    change r=r' at g
    subst q' r'
    rw [L.yz _ _ _ _ (sub (st (us (vu ha)))) (sub (st (us (vu hb))))]
  intro U us ok'
  refine bad_pairs (F := H) (G := F) cap (fun t => t.2.2) Prod.fst ?_
    (fun _ h => (good _ (st (us h))).2) ?_ ?_
  · intro a ha
    have m := mem (sub (st (us ha)))
    exact ⟨m.2.2,m.1⟩
  · intro a ha
    by_contra c
    exact bad a (st (us ha)) (oblique (col (sub (st (us ha)))) (ok a (us ha)) (ok' a ha) c)
  rintro ⟨p,q,r⟩ ha ⟨p',q',r'⟩ hb e h
  change r=r' at e
  change p=p' at h
  subst r' p'
  rw [L.xz _ _ _ _ (sub (st (us ha))) (sub (st (us hb)))]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def restrictTable (L : Latin) (T : Finset Triple) (sub : T ⊆ L.T) : Latin where
  A := L.A
  B := L.B
  C := L.C
  T := T
  sub := sub.trans L.sub
  xy := fun _ _ _ _ h i => L.xy _ _ _ _ (sub h) (sub i)
  xz := fun _ _ _ _ h i => L.xz _ _ _ _ (sub h) (sub i)
  yz := fun _ _ _ _ h i => L.yz _ _ _ _ (sub h) (sub i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma restrict_cubes {S : Finset Triple} (st : S ⊆ L.T) :
    (restrictTable L S st).cubes ⊆ L.cubes := by
  have hit {x z q b : P} (h : (restrictTable L S st).link x z q b) : L.link x z q b := by
    obtain ⟨r,m,g,j⟩ := h
    exact ⟨r,m,st g,st j⟩
  intro u hu
  obtain ⟨m,⟨a,b⟩,c,e⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨m,⟨hit a,hit b⟩,hit c,hit e⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma thin_bad {S : Finset Triple} {H : Curve}
    (h : Energy.Planar A k L) (st : S ⊆ L.T)
    (reg : ∀ a ∈ S, Regular F a.1 ∧ Regular H a.2.2)
    (mass : A.card^2 ≤ C*S.card) (big : 2*C*(6*k) ≤ A.card) :
    A.card^2 ≤ 2*C*(S.filter (proper F (X 0) H)).card := by
  let T := S.filter fun a => ¬ proper F (X 0) H a
  have cost : T.card ≤ 6*k*A.card :=
    bad_guided (capped_of_green h.cap) (valid_all h) (valid_lines h)
      ((filter_subset ..).trans st) (fun _ e => reg _ (mem_filter.mp e).1)
      (fun _ e => (mem_filter.mp e).2)
  have le : 2*C*T.card ≤ A.card^2 := calc
    _ ≤ 2*C*(6*k*A.card) := Nat.mul_le_mul_left _ cost
    _ ≤ _ := by rw [← mul_assoc,sq];exact Nat.mul_le_mul_right _ big
  rw [← card_filter_add_card_filter_not (proper F (X 0) H),mul_add] at mass
  rw [mul_assoc] at le ⊢
  unfold T at le
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem guided_cubes (k d C : ℕ) : ∃ R N : ℕ, 0 < R ∧
    ∀ {A : Finset P} {L : Latin} {S : Finset Triple} {F H : Curve}, N ≤ A.card →
      Energy.Planar A k L → S ⊆ L.T → A.card^2 ≤ C*S.card →
      F.totalDegree ≤ d → H.totalDegree ≤ d →
      (∀ a ∈ S, Regular F a.1 ∧ Regular H a.2.2) →
      A.card^5 ≤ R * L.cubes.card := by
  obtain ⟨m,link⟩ := from_joins d
  obtain ⟨R,N,rp,enough⟩ := linked_cubes k m (2*C)
  refine ⟨R,max N (2*C*(6*k)),rp,?_⟩
  intro A L S F H big planar st mass df dh reg
  let T := S.filter (proper F (X 0) H)
  have sub : T ⊆ S := filter_subset ..
  have ts := sub.trans st
  have many : A.card^2 ≤ 2*C*T.card :=
    thin_bad planar st reg mass ((le_max_right ..).trans big)
  have labels : Linked (restrictTable L T ts) m :=
    link df dh (fun _ g => ⟨(reg _ (sub g)).1.1,(reg _ (sub g)).2.1,(mem_filter.mp g).2⟩)
  exact (enough (L := restrictTable L T ts) ((le_max_left ..).trans big) le_rfl (capped_of_green planar.cap) planar.rows
    (card_le_card planar.cols) (card_le_card planar.out) labels many).trans
    (Nat.mul_le_mul_left _ (card_le_card (restrict_cubes ts)))
end
end OrchardRoots.Cross
end
section
namespace OrchardRoots.Cross
open Motion Web Finset MvPolynomial
open scoped Classical
noncomputable section

end
end OrchardRoots.Cross
end
end
