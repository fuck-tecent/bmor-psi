import Conjectures.Cuts.Refute2dd41a34ed2b63d053bc4aa9.Erdos188Geo12

/-!
Erdős 188: finite marginal extraction and a two-limit obstruction.
Assuming only a finitely additive mean on bounded functions and two
off-diagonal correlation limits, we construct a Borel coloring obeying
the required constraints a.e. for a dense family of unit directions.
This contradicts the independently verified geometric/density chain.

No integral is used here. At stage n take a finite disjoint net of small
open squares, select centers at a decreasing threshold and enlarge their
squares. Adjacent pairs, missed eight-point windows, and losses between
successive stages are charged to finitely many local moment tests.
Area packing controls the total cost independently of the mesh size.
Finite simultaneous samples and diagonal Boolean selection then suffice.
-/

-- SampleBase.lean
namespace Erdos188.Repair.Sample
open Mixed Mixed.Coordinates Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A finite sample can repeat a point. No probabilistic primitives. -/
def total {α : Type} (L : List α) (g : α → R) : R :=
  match L with
  | [] => 0
  | x :: xs => g x + total xs g

def Pay {α : Type} (L : List α) (g : α → R) (a : R) :=
  total L g ≤ (L.length:R) * a

/-- Uniform modulus for mean-square differences, but the finite sample
may depend on the precision and on a finite list of tested sites. -/
def Model (D : Pt R → Prop) (δ : R → R) (e : R)
    (X : List (Pt R)) (L : List (Pt R → R)) :=
  L ≠ [] ∧
  (∀ f ∈ L, ∀ x,D x → 0 ≤ f x ∧ f x ≤ 1) ∧
  (∀ f ∈ L, ∀ x v,D x → D v → norm2 v=1 → ∃ j<8, 1/8 ≤ f (window x v j)) ∧
  (∀ x ∈ X, ∀ v ∈ X, D x → D v → norm2 v=1 →
    Pay L (fun f => f x * f (window x v 1)) e) ∧
  ∀ x ∈ X, ∀ y ∈ X, D x → D y → ∀ r : R, e ≤ r → Box x (δ r) y →
    Pay L (fun f => (f x - f y)^2) r

def Approximation (D : Pt R → Prop) :=
  ∃ δ : R → R, (∀ r,0 < r → 0 < δ r) ∧
  ∀ e : R, 0 < e → ∀ X : List (Pt R), ∃ L, Model D δ e X L

end Erdos188.Repair.Sample

-- SampleMean.lean
namespace Erdos188.Repair.Sample.Smooth
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {D : Pt R → Prop} {x y z v : Pt R} {s t r ε δ c : R}

variable {α β : Type} {l : List α} {m : List β} {f g : α → R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem collapse (l : List α) (a : R) : total l (fun _=>a) = (l.length:R)*a := by
  induction l with
  | nil => simp only [total,List.length_nil,Erdos188.OrderFacts.rule_natCast_zero]; grind
  | cons x l ih => simp only [total,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ,ih]; grind

theorem count_pos (l : List α) (hl : l ≠ []) : 0<(l.length:R) := by
  suffices h : ∀ n : Nat, 0 < n → 0 < (n:R) from h _ (by cases l <;> simp_all)
  intro n
  induction n with
  | zero => intro;omega
  | succ n ih =>
    rw [Erdos188.OrderFacts.rule_natCast_succ]
    by_cases h : 0<n
    · have := ih h;grind
    · rw [show n=0 by omega,Erdos188.OrderFacts.rule_natCast_zero];grind

theorem total_mono (l : List α) (h : ∀ x∈l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => exact Std.le_refl _
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    rw [total,total];grind

def avg (l : List α) (f : α→R) := total l f * (l.length:R)⁻¹

theorem avg_unscale (hl : l ≠ []) (f : α→R) :
    avg l f * (l.length:R) = total l f := by
  have := count_pos (R:=R) l hl
  unfold avg;grind

theorem avg_le (hl : l ≠ []) : avg l f ≤ c ↔ total l f ≤ (l.length:R)*c := by
  have p := count_pos (R:=R) l hl
  have u := avg_unscale hl f
  constructor
  · intro h;have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right h (show 0≤(l.length:R) by grind);grind
  · intro h;apply Std.not_lt.mp; intro b;have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right b p;grind

theorem le_avg (hl : l ≠ []) : c ≤ avg l f ↔ (l.length:R)*c ≤ total l f := by
  have p := count_pos (R:=R) l hl
  have u := avg_unscale hl f
  constructor
  · intro h;have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right h (show 0≤(l.length:R) by grind);grind
  · intro h;apply Std.not_lt.mp; intro b;have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right b p;grind

theorem upp (hl : l ≠ []) (h : ∀ x∈l,f x≤c) : avg l f ≤ c := by
  rw [avg_le hl, ← collapse];exact total_mono l h
theorem low (hl : l ≠ []) (h : ∀ x∈l,c≤f x) : c≤avg l f := by
  rw [le_avg hl, ← collapse];exact total_mono l h

section Ring
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem avg_add (l : List α) (f g : α → R) :
    avg l (fun x => f x + g x) = avg l f + avg l g := by
  have a : total l (fun x => f x + g x) = total l f + total l g := by
    induction l <;> simp only [total, *] <;> grind
  unfold avg;rw [a];grind
theorem avg_mul (l : List α) (a : R) (f : α → R) :
    avg l (fun x => a * f x) = a * avg l f := by
  have e : total l (fun x => a * f x) = a * total l f := by
    induction l <;> simp only [total, *] <;> grind
  unfold avg;rw [e];grind
theorem avg_swap (l : List α) (m : List β) (f : α → β → R) :
    avg l (fun x => avg m (f x)) = avg m (fun y => avg l (fun x=>f x y)) := by
  have b (l : List α) : total l (fun x => total m (f x)) =
      total m (fun y => total l (fun x=>f x y)) := by
    induction l with
    | nil => simp only [total,collapse];grind
    | cons x l ih =>
      rw [total,ih]
      clear ih
      induction m with
      | nil => simp only [total];grind
      | cons y m he => simp only [total] at he ⊢;grind
  have e {γ : Type} (k : List γ) (a : R) (F : γ→R) :
      total k (fun x => F x*a) = total k F*a := by
    induction k <;> simp only [total, *] <;> grind
  unfold avg; rw [e,e,b];grind
theorem avg_map (l : List α) (G : α → β) (F : β → R) :
    avg (l.map G) F = avg l (fun x=>F (G x)) := by
  have e : total (l.map G) F = total l (fun x=>F (G x)) := by
    induction l <;> simp only [total,List.map_cons,List.map_nil, *]
  unfold avg;rw [List.length_map,e]
end Ring

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem avg_mul_r (l : List α) (f : α → R) (a : R) :
    avg l (fun x => f x * a) = avg l f * a := by
  rw [show (fun x=>f x * a) = (fun x=>a * f x) by funext x;grind,avg_mul];grind

theorem avg_prod (l : List α) (m : List β) (f g : α → β → R) :
    avg l (fun x => avg m (f x) * avg m (g x)) =
    avg m (fun i => avg m (fun j => avg l (fun x=>f x i*g x j))) := by
  rw [show (fun x => avg m (f x) * avg m (g x)) =
    (fun x => avg m (fun i => avg m (fun j => f x i * g x j))) by
      funext x; simp only [avg_mul,avg_mul_r]]
  rw [avg_swap l m (fun x i => avg m (fun j=>f x i*g x j))]
  congr 1
  funext i
  exact avg_swap l m (fun x j => f x i * g x j)

theorem avg_dist (l : List α) (f g : α → R) :
    avg l (fun x => (f x-g x)^2) =
      avg l (fun x=>f x*f x)+avg l (fun x=>g x*g x)+
        (-2:R)*avg l (fun x=>f x*g x) := by
  rw [← avg_mul, ← avg_add, ← avg_add]
  congr 1
  funext x
  grind
end Algebra

theorem one_outlier (l : List α) (hn : l.Nodup) (f : α → R) (c a : R)
    (cap : ∀ i∈l, 0≤f i ∧ f i≤1) (hc : 0≤c ∧ c≤1)
    (ap : 0≤a) (bad : α → Prop)
    (uniq : ∀ i j, bad i → bad j → i=j)
    (rest : ∀ i∈l, ¬bad i → c-a≤f i ∧ f i≤c+a) :
    (l.length:R)*(c-a)-1 ≤ total l f ∧ total l f ≤ (l.length:R)*(c+a)+1 := by
  induction l with
  | nil => simp only [List.length_nil,Erdos188.OrderFacts.rule_natCast_zero,total];grind
  | cons i l ih =>
    obtain ⟨oi,nd⟩ := List.nodup_cons.mp hn
    have all := fun j hj => rest j (List.mem_cons_of_mem i (l:=l) hj)
    rw [total,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    by_cases hi : bad i
    · have h (j) (hj : j∈l) := all j hj (fun b => oi ((uniq i j hi b).symm ▸ hj))
      have upper : total l f ≤ (l.length:R)*(c+a) := by
        rw [← collapse]; exact total_mono l fun j hj => (h j hj).2
      have lower : (l.length:R)*(c-a) ≤ total l f := by
        rw [← collapse]; exact total_mono l fun j hj => (h j hj).1
      have := cap i (by simp)
      grind
    · have k := rest i (by simp) hi
      have e := ih nd (fun j hj => cap j (by simp [hj])) all
      grind


theorem one_outlier_avg (l : List α) (hl : l ≠ []) (hn : l.Nodup)
    (f : α → R) (c a : R) (large : 1 ≤ (l.length:R)*a)
    (cap : ∀ i∈l, 0≤f i ∧ f i≤1) (hc : 0≤c ∧ c≤1)
    (ap : 0≤a) (bad : α → Prop)
    (uniq : ∀ i j, bad i → bad j → i=j)
    (rest : ∀ i∈l, ¬bad i → c-a≤f i ∧ f i≤c+a) :
    c-2*a ≤ avg l f ∧ avg l f ≤ c+2*a := by
  have h := one_outlier l hn f c a cap hc ap bad uniq rest
  rw [avg_le hl,le_avg hl];grind

theorem avg_nonneg (hl : l≠[]) (h : ∀ x∈l,0≤f x) : 0≤avg l f := low hl h

theorem count_large (complete : Complete R) (a : R) (ha : 0<a) :
    ∃ n : Nat, n≠0 ∧ 1≤(n:R)*a := by
  obtain ⟨n,u⟩ := arch complete a⁻¹
  have v := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right u ha
  have w : a⁻¹*a=1 := by grind
  have p : 1≤(n:R)*a := by grind
  refine ⟨n,?_,p⟩
  intro e; rw [e,Erdos188.OrderFacts.rule_natCast_zero] at p;grind


def Bounded {S : Type} [Field S] [LE S] (f : α → S) := ∃ k,∀ a,-k≤f a ∧ f a≤k

theorem Bounded.const (c : R) : Bounded (fun _ : α => c) := by
  by_cases h : 0≤c
  · exact ⟨c,fun _ => by grind⟩
  · exact ⟨-c,fun _ => by grind⟩
theorem Bounded.add (hf : Bounded f) (hg : Bounded g) : Bounded (fun a=>f a+g a) := by
  obtain ⟨u,a⟩ := hf;obtain ⟨v,b⟩ := hg
  exact ⟨u+v,fun x=>by have := a x;have := b x;grind⟩
theorem Bounded.scale (hf : Bounded f) (c : R) : Bounded (fun a=>c*f a) := by
  obtain ⟨u,a⟩ := hf
  by_cases h : 0≤c
  · refine ⟨c*u,fun x=> ?_⟩
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (a x).1 h
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (a x).2 h
    grind
  · refine ⟨-(c*u),fun x=> ?_⟩
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonpos_left (a x).1 (show c≤0 by grind)
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonpos_left (a x).2 (show c≤0 by grind)
    grind

/-- Only the values on bounded functions matter. The ambient sample type
has no measurable-space structure, and no countable additivity is required. -/
structure Mean (G R : Type) [Field R] [LE R] where
  val : (G→R)→R
  const : ∀ c, val (fun _=>c)=c
  add : ∀ f g, Bounded f → Bounded g → val (fun a=>f a+g a)=val f+val g
  mul : ∀ c f, Bounded f → val (fun a=>c*f a)=c*val f
  mono : ∀ f g, Bounded f → Bounded g → (∀ a,f a≤g a) → val f≤val g

theorem Mean.some_le (M : Mean α R) (hf : Bounded f) (hm : M.val f = 0) :
    ∃ x, f x ≤ 1 := by
  apply Classical.byContradiction
  intro h
  have u := M.mono (fun _=>1) f (Bounded.const _) hf (fun x => by
    have n : ¬ f x≤1 := fun a=>h ⟨x,a⟩
    grind)
  rw [M.const,hm] at u
  grind

end Erdos188.Repair.Sample.Smooth

-- SampleLaw.lean
namespace Erdos188.Repair.Sample.Smooth
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {D : Pt R → Prop} {x y z v : Pt R} {s t r ε δ c : R}


variable {G I : Type} {M : Mean G R} {Y : I → G → R}

def fluct (M : Mean G R) (Y : I → G → R) (i : I) (g : G) :=
  Y i g - M.val (Y i)

def error (M : Mean G R) (Y : I → G → R) (L : List G) (i : I) :=
  total L (fluct M Y i)

def squareLoss (M : Mean G R) (Y : I → G → R) (L : List G) (T : List I) :=
  total T (fun i => (error M Y L i)^2)

theorem center (M : Mean G R) (i : I) (h : ∀ i g,0≤Y i g ∧ Y i g≤1) :
    Bounded (fluct M Y i) ∧ M.val (fluct M Y i)=0 ∧
      ∀ g, (fluct M Y i g)^2 ≤ 1 := by
  have hb : Bounded (Y i) := ⟨1,fun g => by have := h i g;grind⟩
  have a := M.mono (fun _=>0) (Y i) (Bounded.const _) hb (fun g=>(h i g).1)
  have b := M.mono (Y i) (fun _=>1) hb (Bounded.const _) (fun g=>(h i g).2)
  rw [M.const] at a b
  have bound (g : G) : -1≤fluct M Y i g ∧ fluct M Y i g≤1 := by
    have := h i g; unfold fluct;grind
  refine ⟨⟨1,bound⟩,?_,?_⟩
  · rw [show fluct M Y i = (fun g=>Y i g + (-M.val (Y i))) by funext g;unfold fluct;grind,
        M.add _ _ hb (Bounded.const _), M.const];grind
  · intro g
    have p := bound g
    have := Erdos188.OrderFacts.rule_mul_nonneg (show 0 ≤ 1-fluct M Y i g by grind)
      (show 0 ≤ 1+fluct M Y i g by grind)
    grind

theorem centered_weighted (M : Mean G R) (T : List I) (w : I→R)
    (h : ∀ i g,0≤Y i g ∧ Y i g≤1) :
    Bounded (fun g=> total T (fun i=>w i * fluct M Y i g)) ∧
    M.val (fun g=>total T (fun i=>w i * fluct M Y i g)) = 0 := by
  induction T with
  | nil => exact ⟨Bounded.const _,M.const _⟩
  | cons i T ih =>
    obtain ⟨b,z,_⟩ := center M i h
    refine ⟨(b.scale (w i)).add ih.1,?_⟩
    simp only [total]
    rw [M.add _ _ (b.scale (w i)) ih.1, M.mul _ _ b, ih.2,z]
    grind

theorem square_step (T : List I) (w z : I→R) (h : ∀ i,(z i)^2≤1) :
    total T (fun i => (z i+w i)^2) ≤
      total T (fun i=>(w i)^2) + 2*total T (fun i=>w i*z i) + (T.length:R) := by
  induction T with
  | nil => simp only [total,List.length_nil,Erdos188.OrderFacts.rule_natCast_zero];grind
  | cons i T ih =>
    simp only [total,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
    have := h i
    grind

/-- Greedy finite marginal approximation without finite-dimensional topology.
At each step one sample has small signed discrepancy against the current errors. -/
theorem build (M : Mean G R) (T : List I)
    (h : ∀ i g,0≤Y i g ∧ Y i g≤1) (n : Nat) :
    ∃ L : List G, L.length=n ∧ squareLoss M Y L T ≤ (n:R)*((T.length:R)+2) := by
  induction n with
  | zero =>
    refine ⟨[],rfl,?_⟩
    unfold squareLoss error
    simp only [total,collapse,Erdos188.OrderFacts.rule_natCast_zero];grind
  | succ n ih =>
    obtain ⟨L,len,b⟩ := ih
    have u := centered_weighted M T (error M Y L) h
    obtain ⟨g,k⟩ := M.some_le u.1 u.2
    have w := square_step T (error M Y L) (fun i=>fluct M Y i g) (fun i=>(center M i h).2.2 g)
    refine ⟨g::L, by simp [len],?_⟩
    rw [Erdos188.OrderFacts.rule_natCast_succ]
    have d : squareLoss M Y (g::L) T ≤ squareLoss M Y L T +
        2*total T (fun i=>error M Y L i*fluct M Y i g)+(T.length:R) := w
    grind only

theorem count_nn (T : List I) : 0 ≤ (T.length:R) := by
  by_cases h : T=[]
  · rw [h,List.length_nil,Erdos188.OrderFacts.rule_natCast_zero]
  · have := count_pos (R:=R) T h;grind

theorem loss_nonneg (M : Mean G R) (Y : I → G → R) (L : List G) (T : List I) :
    0 ≤ squareLoss M Y L T := by
  induction T with
  | nil => exact Std.le_refl _
  | cons i T ih =>
    unfold squareLoss at ih ⊢
    rw [total]
    have := Erdos188.OrderFacts.rule_sq_nonneg (a:=error M Y L i)
    grind only

theorem pay_coordinate (M : Mean G R) (Y : I → G → R) (L : List G) (T : List I)
    (i : I) (hi : i∈T) : (error M Y L i)^2 ≤ squareLoss M Y L T := by
  induction T with
  | nil => cases hi
  | cons j T ih =>
    have e : squareLoss M Y L (j::T) = (error M Y L j)^2 + squareLoss M Y L T := rfl
    rw [e]
    rcases List.mem_cons.mp hi with hj | h
    · rw [hj];have := loss_nonneg M Y L T;grind only
    · have := ih h
      have := Erdos188.OrderFacts.rule_sq_nonneg (a:=error M Y L j)
      grind only

omit [IsStrictOrderedRing R] in
theorem error_identity (M : Mean G R) (Y : I → G → R) (L : List G) (i : I) :
    error M Y L i = total L (Y i) - (L.length:R)*M.val (Y i) := by
  induction L with
  | nil => simp only [error,total,List.length_nil,Erdos188.OrderFacts.rule_natCast_zero];grind
  | cons g L ih =>
    unfold error at ih ⊢
    rw [total,total,ih,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ,fluct]
    grind

theorem sq_le_bounds {a b : R} (ab : a^2≤b^2) (p : 0≤b) : -b≤a ∧ a≤b := by
  constructor
  · apply Std.not_lt.mp;intro t
    have := Erdos188.OrderFacts.rule_mul_pos (show 0< -a-b by grind) (show 0< -a+b by grind);grind
  · apply Std.not_lt.mp;intro t
    have := Erdos188.OrderFacts.rule_mul_pos (show 0<a-b by grind) (show 0<a+b by grind);grind

theorem empirical (complete : Complete R) (M : Mean G R) (Y : I → G → R)
    (h : ∀ i g,0≤Y i g ∧ Y i g≤1) (T : List I) (ep : 0<ε) :
    ∃ L : List G, L≠[] ∧ ∀ i∈T,
      M.val (Y i)-ε ≤ avg L (Y i) ∧ avg L (Y i) ≤ M.val (Y i)+ε := by
  have up := Erdos188.OrderFacts.rule_sq_pos (show ε≠0 by grind)
  obtain ⟨n,k⟩ := arch complete (((T.length:R)+2)*(ε^2)⁻¹)
  have s := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right k up
  have eq : ((T.length:R)+2)*(ε^2)⁻¹*ε^2=(T.length:R)+2 := by grind
  rw [eq] at s
  have tp := count_nn (R:=R) T
  have np : 0<(n:R) := by
    have := Erdos188.OrderFacts.rule_mul_pos (show 0<(T.length:R)+2 by grind)
      (Erdos188.OrderFacts.rule_inv_pos_iff.mpr up)
    grind only
  have bd : (n:R)*((T.length:R)+2) ≤ ((n:R)*ε)^2 := by
    have := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left s np
    grind only
  obtain ⟨L,len,b⟩ := build M T h n
  have ne : L≠[] := by
    intro e;rw [e,List.length_nil] at len
    rw [←len,Erdos188.OrderFacts.rule_natCast_zero] at np;grind
  refine ⟨L,ne,?_⟩
  intro i hi
  have w := pay_coordinate M Y L T i hi
  have t := sq_le_bounds (Std.le_trans w (Std.le_trans b bd))
    (show 0≤(n:R)*ε by have := Erdos188.OrderFacts.rule_mul_pos np ep;grind)
  rw [error_identity,len] at t
  rw [le_avg ne,avg_le ne,len]
  grind only


def cov (M : Mean G R) (X : G→Pt R→R) (x y : Pt R) :=
  M.val (fun g=>X g x*X g y)

/-- The only spectral data needed. No assumption about measurability or
countable additivity; no value prescribed on the diagonal x=y. -/
structure Law (D : Pt R → Prop) (M : Mean G R) (X : G→Pt R→R) (c : R) : Prop where
  cap : ∀ g x,0≤X g x ∧ X g x≤1
  hits : ∀ g x v,D x→D v→norm2 v=1→∃ j<8,X g (window x v j)=1
  range : 0≤c ∧ c≤1
  near : ∀ ε:R,0<ε→∃ d:R,0<d ∧ ∀ x y,D x→D y→
    (x≠y→sqd x y < d→Within ε c (cov M X x y)) ∧
    (Within d 1 (sqd x y)→cov M X x y≤ε)

theorem unit_mul {a b : R} (h : 0≤a ∧ a≤1) (k : 0≤b ∧ b≤1) :
    0≤a*b ∧ a*b≤1 := by
  have e := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left k.2 h.1
  exact ⟨Erdos188.OrderFacts.rule_mul_nonneg h.1 k.1,by grind⟩

theorem square_small {d a b : R} (d1 : d≤1) (h : Within d a b) :
    (a-b)^2 < d := by
  unfold Within at h
  have := Erdos188.OrderFacts.rule_mul_pos (show 0<d-a+b by grind) (show 0<d+a-b by grind)
  have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left d1 (show 0≤d by grind)
  grind

theorem square_unit {d a b w : R} (d1 : d≤1) (h : Within d (a+w) b) (k : w^2≤1) :
    Within (3*d) (w^2) ((a-b)^2) := by
  have n := square_small d1 h
  have e := sq_le_bounds (b:=1) (a:=w) (by grind) (by grind)
  unfold Within at h ⊢
  have l : -d≤w*(b-a-w) ∧ w*(b-a-w)≤d := by
    by_cases p : 0≤w
    · have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (show b-a-w≤d by grind) p
      have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (show -d≤b-a-w by grind) p
      have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left e.2 (show 0≤d by grind)
      grind
    · have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonpos_left (show b-a-w≤d by grind) (show w≤0 by grind)
      have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonpos_left (show -d≤b-a-w by grind) (show w≤0 by grind)
      have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left e.1 (show 0≤d by grind)
      grind
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=a+w-b)
  grind

theorem sq_unit {d : R} (d1 : d≤1) (h : Box (window x v 1) d y) (u : norm2 v=1) :
    Within (6*d) 1 (sqd x y) := by
  have a : Within d (x.1+v.1) y.1 := by
    have k := h.1;unfold window at k;dsimp only at k
    rw [show (1:Nat)=(0:Nat)+1 by rfl,Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero] at k
    unfold Within at k ⊢;grind
  have b : Within d (x.2+v.2) y.2 := by
    have k := h.2;unfold window at k;dsimp only at k
    rw [show (1:Nat)=(0:Nat)+1 by rfl,Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero] at k
    unfold Within at k ⊢;grind
  unfold norm2 at u
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=v.1)
  have := Erdos188.OrderFacts.rule_sq_nonneg (a:=v.2)
  have k := square_unit d1 a (by grind)
  have l := square_unit d1 b (by grind)
  unfold Within at k l ⊢;unfold sqd;grind


variable {X : G→Pt R→R} {d : R}

def Good (D : Pt R → Prop) (M : Mean G R) (X : G→Pt R→R) (c r d : R) :=
  0<d ∧ d≤1 ∧ ∀ x y,D x→D y→
    (x≠y→Box x d y→Within (r/16) c (cov M X x y)) ∧
    ∀ v, norm2 v=1 → Box (window x v 1) d y → cov M X x y≤r/16

theorem Good.up (g : Good D M X c s d) (sr : s≤r) : Good D M X c r d := by
  refine ⟨g.1,g.2.1,fun x y dx dy => ?_⟩
  obtain ⟨n,u⟩ := g.2.2 x y dx dy
  exact ⟨fun ne b=>(n ne b).widen (by grind),fun v h b=>by have := u v h b;grind⟩

theorem Good.down (g : Good D M X c s d) (p : 0<t) (td : t≤d) :
    Good D M X c s t :=
  ⟨p,Std.le_trans td g.2.1,fun x y dx dy =>
    ⟨fun ne b=>(g.2.2 x y dx dy).1 ne (b.enlarge td),
     fun v h b=>(g.2.2 x y dx dy).2 v h (b.enlarge td)⟩⟩

theorem Law.scale (law : Law D M X c) (p : 0<r) :
    ∃ d,Good D M X c r d := by
  obtain ⟨ρ,hρ,near⟩ := law.near (r/16) (by grind)
  obtain ⟨d,dp,d1,dρ⟩ : ∃ d:R,0<d ∧ d≤1 ∧ 6*d≤ρ := by
    by_cases h : 6≤ρ
    · exact ⟨1,by grind⟩
    · exact ⟨ρ/6,by grind⟩
  refine ⟨d,dp,d1,fun x y dx dy=>?_⟩
  obtain ⟨a,b⟩ := near x y dx dy
  constructor
  · intro ne h
    have := square_small d1 h.1
    have := square_small d1 h.2
    exact a ne (by unfold sqd;grind only)
  · intro v u h; exact b ((sq_unit d1 h u).widen dρ)

/-- Joint selection: later blur scales shrink, but the modulus δ is fixed
once and for all and works simultaneously at all coarser tolerances. -/
theorem Law.modulus (law : Law D M X c) (complete : Complete R) :
    ∃ δ:R→R,(∀ r,0<r → 0<δ r) ∧ (∀ s r,0<s→s≤r→δ s≤δ r) ∧
      ∀ r,0<r→Good D M X c r (3*δ r) := by
  have one (r : R) : ∃ z : R,0<r →
      0<z ∧ Good D M X c r (3*z) ∧
      (∀ t,Good D M X c r t→t≤8*z) ∧ ∀ y,y<8*z→∃ t,Good D M X c r t ∧ y<t := by
    by_cases p : 0<r
    · obtain ⟨d,g⟩ := law.scale p
      obtain ⟨u,up,approach⟩ := complete (Good D M X c r) ⟨d,g⟩ ⟨1,fun _ h=>h.2.1⟩
      have du := up _ g
      have pu : 0<u := by have := g.1;grind
      obtain ⟨t,gt,tt⟩ := approach (3*(u/8)) (by grind)
      refine ⟨u/8,fun _=>⟨by grind,gt.down (by grind) (by grind),?_⟩⟩
      rw [show 8*(u/8)=u by grind]
      exact ⟨up,approach⟩
    · exact ⟨0,fun q=>False.elim (p q)⟩
  let δ := fun r => Classical.choose (one r)
  have prop (r) := Classical.choose_spec (one r)
  refine ⟨δ,fun r p=>(prop r p).1,?_,fun r p=>(prop r p).2.1⟩
  intro s r p sr
  have q : 0<r := by grind
  apply Std.not_lt.mp
  intro b
  obtain ⟨t,gt,tt⟩ := (prop s p).2.2.2 (8*δ r) (show 8*δ r<8*δ s by grind)
  have tr : t≤8*δ r := (prop r q).2.2.1 _ (gt.up sr)
  exact (Std.not_lt.mpr tr) tt

end Erdos188.Repair.Sample.Smooth

-- RadiusBase.lean
namespace Erdos188.Radius
open Mixed Mixed.Coordinates

variable {R : Type} [Field R]

structure Base (F : R→Prop) : Prop where
  nat : ∀ n : Nat,F (n:R)
  add : ∀ {x y}, F x→F y→F (x+y)
  sub : ∀ {x y}, F x→F y→F (x-y)
  mul : ∀ {x y}, F x→F y→F (x*y)
  inv : ∀ {x}, F x→x≠0→F (x⁻¹)

def D (F : R→Prop) (x : Pt R) := F x.1 ∧ F x.2
def K (F : R→Prop) (x : Pt R) := D F x ∧ norm2 x=1
def cm (x y : Pt R) : Pt R := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)

end Erdos188.Radius

-- SampleBlur.lean
namespace Erdos188.Repair.Sample.Smooth
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {D : Pt R → Prop} {x y z v : Pt R} {s t r ε δ c : R}


variable {G : Type} {M : Mean G R} {X : G → Pt R → R} {H : List (Pt R)} {L : List G}
  {a b : Pt R}

def sh (x a : Pt R) : Pt R := (x.1+a.1,x.2+a.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem one_sh (x v : Pt R) : window x v 1 = sh x v := by
  unfold window sh
  rw [show (1:Nat)=(0:Nat)+1 by rfl,Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero]
  exact Prod.ext (by dsimp;grind) (by dsimp;grind)
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sh_window (x v a : Pt R) (j : Nat) :
    sh (window x v j) a = window (sh x a) v j := by
  unfold window sh
  exact Prod.ext (by dsimp;grind) (by dsimp;grind)
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sh_cancel {x a b : Pt R} (h : sh x a=sh x b) : a=b := by
  have e := congrArg Prod.fst h; have g := congrArg Prod.snd h
  dsimp [sh] at e g
  exact Prod.ext (by grind) (by grind)

def Tiny (D : Pt R→Prop) (s : R) (H : List (Pt R)) :=
  H.Nodup ∧ ∀ a∈H,D a ∧ Box (0,0) s a

theorem tiny (dn : ∀ x : Pt R,∀ r : R,0<r→∃ a,D a ∧ Box x r a)
    (n : Nat) (sp : 0<s) :
    ∃ H : List (Pt R),H.length=n ∧ Tiny D s H := by
  induction n generalizing s with
  | zero => exact ⟨[],rfl,by simp [Tiny]⟩
  | succ n ih =>
    obtain ⟨a,da,u⟩ := dn (s/2,0) (s/8) (by grind)
    obtain ⟨H,len,nd,rest⟩ := ih (s:=s/4) (by grind)
    dsimp [Box,Within] at u
    have out : a∉H := by
      intro k;have := (rest _ k).2.1
      dsimp [Within] at this;grind
    refine ⟨a::H, by simp [len],List.nodup_cons.mpr ⟨out,nd⟩,?_⟩
    intro b h
    rcases List.mem_cons.mp h with h|h
    · subst b;exact ⟨da,by dsimp [Box,Within];grind⟩
    · exact ⟨(rest _ h).1,(rest _ h).2.enlarge (by grind)⟩

theorem sh_near (h : Box (0,0) s a) (x : Pt R) :
    Box x s (sh x a) := by
  dsimp [Box,Within,sh] at h ⊢
  grind only

theorem spread (ha : Box (0,0) s a) (hb : Box (0,0) s b) (sr : s≤r)
    (p : Box x r y) : Box (sh x a) (3*r) (sh y b) :=
  (((sh_near ha x).reverse.join p).join (sh_near hb y)).enlarge (by grind)

theorem along (ha : Box (0,0) s a) (hb : Box (0,0) s b) (sp : 0<s) (x v : Pt R) :
    Box (window (sh x a) v 1) (3*s) (sh (window x v 1) b) := by
  rw [← sh_window]
  exact spread ha hb (Std.le_refl _) (Box.same _ sp)

def blur (H : List (Pt R)) (X : G→Pt R→R) (g : G) (x : Pt R) :=
  avg H (fun a=>X g (sh x a))

theorem blur_cap (law : Law D M X c) (hn : H≠[]) (g : G) (x : Pt R) :
    0≤blur H X g x ∧ blur H X g x≤1 :=
  ⟨low hn fun _ _=>(law.cap g _).1,upp hn fun _ _=>(law.cap g _).2⟩

def sum8 (f : Nat→R) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7

theorem summand (f : Nat→R) (j : Nat) (lt : j<8) (h : ∀ j,0≤f j) :
    f j≤sum8 f := by
  have z := h 0;have o := h 1;have t := h 2;have th := h 3
  have f4 := h 4;have f5 := h 5;have f6 := h 6;have f7 := h 7
  unfold sum8
  have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> grind only

theorem some8 (f : Nat→R) (h : 1≤sum8 f) :
    ∃ j<8, 1/8≤f j := by
  apply Classical.byContradiction
  intro n
  have b (i : Nat) (hi : i<8) : f i<1/8 := Std.not_le.mp (fun k=>n ⟨i,hi,k⟩)
  have z := b 0 (by decide);have o := b 1 (by decide);have t := b 2 (by decide)
  have th := b 3 (by decide);have f4 := b 4 (by decide);have f5 := b 5 (by decide)
  have f6 := b 6 (by decide);have f7 := b 7 (by decide)
  unfold sum8 at h
  grind only

theorem blur_hit (add : ∀ x y,D x→D y→D (sh x y))
    (law : Law D M X c) (hn : H≠[]) (tinyH : Tiny D s H)
    (g : G) (dx : D x) (dv : D v) (unit : norm2 v=1) :
    ∃ j<8,1/8≤blur H X g (window x v j) := by
  apply some8 (fun j=>blur H X g (window x v j))
  have bound : 1≤avg H (fun a=>sum8 (fun j=>X g (sh (window x v j) a))) := by
    apply low hn
    intro a ha
    obtain ⟨j,ltJ,hit⟩ := law.hits g (sh x a) v (add _ _ dx (tinyH.2 _ ha).1) dv unit
    have u := summand (fun j=>X g (sh (window x v j) a)) j ltJ (fun j=>(law.cap g _).1)
    simp only [sh_window,hit] at u ⊢
    exact u
  simp only [sum8,avg_add] at bound
  exact bound


variable {Z : List (Pt R)}

def expanded (Z : List (Pt R)) := Z ++ Z.flatMap (fun x=>Z.map (fun v=>window x v 1))

section Labels
omit [LinearOrder R] [IsStrictOrderedRing R]
theorem expanded_in (hx : x∈Z) : x∈expanded Z :=
  List.mem_append.mpr (Or.inl hx)
theorem expanded_dir (hx : x∈Z) (hv : v∈Z) : window x v 1∈expanded Z :=
  List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨v,hv,rfl⟩⟩))

def tests (Z H : List (Pt R)) : List (Pt R × Pt R) :=
  Z.flatMap fun x=>Z.flatMap fun y=>H.flatMap fun a=>H.map fun b=>(sh x a,sh y b)

theorem tests_in (hx : x∈Z) (hy : y∈Z) (ha : a∈H) (hb : b∈H) :
    (sh x a,sh y b)∈tests Z H :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_flatMap.mpr ⟨y,hy,
    List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩⟩⟩

end Labels
def observed (L : List G) (X : G → Pt R → R) (x y : Pt R) :=
  avg L (fun g=>X g x*X g y)

def Accurate (M : Mean G R) (X : G→Pt R→R) (Z H : List (Pt R)) (L : List G) (ε : R) :=
  L≠[] ∧ ∀ x∈Z,∀ y∈Z,∀a∈H,∀b∈H,
    cov M X (sh x a) (sh y b) - ε/16 ≤ observed L X (sh x a) (sh y b) ∧
    observed L X (sh x a) (sh y b) ≤ cov M X (sh x a) (sh y b) + ε/16

theorem sample (complete : Complete R) (law : Law D M X c)
    (Z H : List (Pt R)) (ep : 0<ε) :
    ∃ L : List G,Accurate M X Z H L ε := by
  let Y := fun p : Pt R × Pt R => fun g : G => X g p.1 * X g p.2
  have b (p) (g) : 0≤Y p g ∧ Y p g≤1 := unit_mul (law.cap _ _) (law.cap _ _)
  obtain ⟨L,hn,u⟩ := empirical complete M Y b (tests Z H) (show 0<ε/16 by grind)
  exact ⟨L,hn,fun _ x _ y _ a _ h => u _ (tests_in x y a h)⟩

theorem obs_bounds (law : Law D M X c) (ln : L≠[]) (x y : Pt R) :
    0≤observed L X x y ∧ observed L X x y≤1 :=
  ⟨low ln fun g _=>(unit_mul (law.cap g x) (law.cap g y)).1,
   upp ln fun g _=>(unit_mul (law.cap g x) (law.cap g y)).2⟩

def mixed (L : List G) (H : List (Pt R)) (X : G→Pt R→R) (x y : Pt R) :=
  avg L (fun g => blur H X g x * blur H X g y)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mixed_reorder (L : List G) (H : List (Pt R)) (X : G → Pt R → R) (x y : Pt R) :
    mixed L H X x y = avg H (fun a=>avg H (fun b=>observed L X (sh x a) (sh y b))) :=
  avg_prod L H (fun g a => X g (sh x a)) (fun g b=>X g (sh y b))

theorem cross_row (add : ∀ x y,D x→D y→D (sh x y))
    (law : Law D M X c) (hn : H≠[]) (tinyH : Tiny D s H)
    (ep : 0<ε) (large : 1≤(H.length:R)*(ε/8))
    (acc : Accurate M X Z H L ε) (hx : x∈Z) (hy : y∈Z) (dx : D x) (dy : D y)
    (er : ε≤r) (st : s≤t) (g : Good D M X c r (3*t)) (near : Box x t y) (ha : a∈H) :
    c-r/4≤avg H (fun b=>observed L X (sh x a) (sh y b)) ∧
    avg H (fun b=>observed L X (sh x a) (sh y b))≤c+r/4 := by
  have hp := count_pos (R:=R) H hn
  have long : 1≤(H.length:R)*(r/8) := by
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (show ε/8≤r/8 by grind)
      (show 0≤(H.length:R) by grind)
    grind only
  rw [show r/4=2*(r/8) by grind]
  apply one_outlier_avg H hn tinyH.1 _ c (r/8) long
    (fun b _=>obs_bounds law acc.1 _ _) law.range (by grind) (fun b=>sh x a=sh y b)
    (fun i j p q=>sh_cancel (p.symm.trans q))
  intro b hb ne
  have ds := tinyH.2 a ha
  have dt := tinyH.2 b hb
  have pr := (g.2.2 _ _ (add _ _ dx ds.1) (add _ _ dy dt.1)).1 ne (spread ds.2 dt.2 st near)
  have cmp := acc.2 _ hx _ hy _ ha _ hb
  unfold Within at pr
  grind only


theorem Cross (add : ∀ x y,D x→D y→D (sh x y))
    (law : Law D M X c) (hn : H≠[]) (tinyH : Tiny D s H)
    (ep : 0<ε) (large : 1≤(H.length:R)*(ε/8))
    (acc : Accurate M X Z H L ε) (hx : x∈Z) (hy : y∈Z) (dx : D x) (dy : D y)
    (er : ε≤r) (st : s≤t) (g : Good D M X c r (3*t)) (near : Box x t y) :
    c-r/4≤mixed L H X x y ∧ mixed L H X x y≤c+r/4 := by
  have row := fun a ha => cross_row add law hn tinyH ep large acc hx hy dx dy er st g near (a:=a) ha
  rw [mixed_reorder]
  exact ⟨low hn fun a ha => (row a ha).1,upp hn fun a ha => (row a ha).2⟩

theorem unit_est (add : ∀ x y,D x→D y→D (sh x y))
    (hn : H≠[]) (tinyH : Tiny D s H)
    (ep : 0<ε) (acc : Accurate M X (expanded Z) H L ε)
    (hx : x∈Z) (hv : v∈Z) (dx : D x) (dv : D v) (u : norm2 v=1)
    (sp : 0<s) (g : Good D M X c ε (3*s)) :
    mixed L H X x (window x v 1) ≤ ε := by
  rw [mixed_reorder]
  apply upp hn
  intro a ha
  apply upp hn
  intro b hb
  have ds := tinyH.2 a ha
  have dt := tinyH.2 b hb
  have dv' : D (window x v 1) := by rw [one_sh];exact add _ _ dx dv
  have pr := (g.2.2 _ _ (add _ _ dx ds.1) (add _ _ dv' dt.1)).2 v u (along ds.2 dt.2 sp x v)
  have cmp := (acc.2 _ (expanded_in hx) _ (expanded_dir hx hv) _ ha _ hb).2
  grind only

theorem dist_est (add : ∀ x y,D x→D y→D (sh x y))
    (law : Law D M X c) (hn : H≠[]) (tinyH : Tiny D s H)
    (ep : 0<ε) (large : 1≤(H.length:R)*(ε/8))
    (acc : Accurate M X Z H L ε) (hx : x∈Z) (hy : y∈Z) (dx : D x) (dy : D y)
    (er : ε≤r) (st : s≤t) (g : Good D M X c r (3*t)) (near : Box x t y) :
    avg L (fun j=>(blur H X j x-blur H X j y)^2) ≤ r := by
  have tp : 0<t := by have := g.1;grind
  have a := (Cross add law hn tinyH ep large acc hx hx dx dx er st g (Box.same _ tp)).2
  have b := (Cross add law hn tinyH ep large acc hy hy dy dy er st g (Box.same _ tp)).2
  have c := (Cross add law hn tinyH ep large acc hx hy dx dy er st g near).1
  unfold mixed at a b c
  rw [avg_dist L (fun j=>blur H X j x) (fun j=>blur H X j y)]
  grind only

theorem Law.approximation (law : Law D M X c) (complete : Complete R)
    (add : ∀ x y,D x→D y→D (sh x y))
    (dn : ∀ x : Pt R,∀ r : R,0<r→∃ a,D a ∧ Box x r a) :
    Approximation D := by
  obtain ⟨δ,pos,mono,good⟩ := law.modulus complete
  refine ⟨δ,pos,?_⟩
  intro ε ep Z
  obtain ⟨n,nn,big⟩ := count_large complete (ε/8) (by grind)
  obtain ⟨H,len,tH⟩ := tiny dn n (pos ε ep)
  have hn : H≠[] := by intro h;rw [h,List.length_nil] at len;exact nn len.symm
  rw [←len] at big
  obtain ⟨L,a⟩ := sample complete law (expanded Z) H ep
  have ln : L.map (blur H X)≠[] := fun h=>a.1 (List.map_eq_nil_iff.mp h)
  refine ⟨L.map (blur H X),ln,?_,?_,?_,?_⟩
  · intro f hf x _
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
    exact blur_cap law hn g x
  · intro f hf x v dx dv u
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hf
    exact blur_hit add law hn tH g dx dv u
  · intro x hx v hv dx dv u
    unfold Pay
    rw [← avg_le ln,avg_map]
    exact unit_est add hn tH ep a hx hv dx dv u (pos ε ep) (good ε ep)
  · intro x hx y hy dx dy r er near
    unfold Pay
    rw [← avg_le ln,avg_map]
    exact dist_est add law hn tH ep big a (expanded_in hx) (expanded_in hy)
      dx dy er (mono ε r ep er) (good r (by grind)) near


end Erdos188.Repair.Sample.Smooth

-- SampleLimit.lean
namespace Erdos188.Repair.Sample
open Mixed Mixed.Coordinates Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
namespace Limit

def Probe (v : Pt R) (A B : Pt R → Prop) (x : Pt R) :=
  (¬(A x ∧ A (window x v 1))) ∧ (∃ j<8,A (window x v j)) ∧
  ∀ j<8,A (window x v j) → B (window x v j)

def Dense (V : Nat → Pt R) :=
  ∀ v : Pt R,norm2 v=1 → ∀ r : R,0<r → ∃ i,norm2 (V i)=1 ∧ Box v r (V i)

def Inner (n : Nat) (x : Pt R) := Box (0,0) ((n:R)+1) x

def Error (V : Nat → Pt R) (n : Nat) (A B : Pt R → Prop) (x : Pt R) :=
  Inner n x ∧ ∃ i ≤ n, ¬Probe (V i) A B x

def Paint (A : Nat → Pt R → Prop) (x : Pt R) :=
  Tail (fun n => A n x)

variable {A : Nat → Pt R → Prop} {x v : Pt R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem legal (h : Tail (fun n => Probe v (A n) (A (n+1)) x)) : ¬ Bad (Paint A) v x := by
  rintro (⟨a,b⟩|m)
  · obtain ⟨_,u,p,q⟩ := (h.both (Tail.both a b)).pick
    exact u.1 ⟨p,q⟩
  · obtain ⟨n,u⟩ := h
    obtain ⟨j,j8,p⟩ := (u n (Nat.le_refl _)).2.1
    apply m j j8
    refine ⟨n,?_⟩
    intro k hk
    induction hk with
    | refl => exact p
    | step e ih => exact (u _ e).2.2 j j8 ih

omit [IsStrictOrderedRing R] in
theorem borel (o : ∀ n, Baire.Open (A n)) : Baire.Borel (Paint A) := by
  have e : Paint A = (fun x => ∃ n, ¬∃ k, ¬A (n+k) x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨n,a⟩
      exact ⟨n,fun ⟨k,u⟩ => u (a _ (by omega))⟩
    · rintro ⟨n,u⟩
      refine ⟨n,?_⟩
      intro k hk
      apply Classical.byContradiction
      intro b
      exact u ⟨k-n,by rwa [Nat.add_sub_of_le hk]⟩
  rw [e]
  exact .union (fun n => .neg (.union (fun k => .neg (.basic (o (n+k))))))

theorem inner_tail (complete : Complete R) (x : Pt R) : Tail (fun n => Inner n x) := by
  obtain ⟨i,a⟩ := arch complete x.1
  obtain ⟨j,b⟩ := arch complete (-x.1)
  obtain ⟨k,c⟩ := arch complete x.2
  obtain ⟨l,d⟩ := arch complete (-x.2)
  refine ⟨i+j+k+l,?_⟩
  intro n hn
  have := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) i n (by omega)
  have := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) j n (by omega)
  have := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) k n (by omega)
  have := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) l n (by omega)
  dsimp [Inner,Box,Within];grind

theorem budget_aux (n : Nat) : ((n:R)+1) * Packs.budget (1:R) n ≤ 1 := by
  induction n with
  | zero => rw [Packs.budget,Erdos188.OrderFacts.rule_natCast_zero];grind
  | succ n h =>
    have := Erdos188.OrderFacts.rule_mul_nonneg (Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n))
      (Std.le_of_lt (positive (show (0:R)<1 by grind) n))
    rw [Packs.budget,Erdos188.OrderFacts.rule_natCast_succ];grind

theorem small (complete : Complete R) (e : R) (ep : 0 < e) :
    ∃ n, 2 * Packs.budget (1:R) n ≤ e := by
  obtain ⟨n,h⟩ := arch complete (2*e⁻¹)
  have a := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left h ep
  rw [show e * (2*e⁻¹) = 2 by grind] at a
  have b := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_left a
    (positive (show (0:R)<1 by grind) n)
  have c := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right (budget_aux (R:=R) n) (Std.le_of_lt ep)
  have d := Erdos188.OrderFacts.rule_mul_pos ep (positive (show (0:R)<1 by grind) n)
  refine ⟨n,?_⟩
  grind

def Good (V : Nat → Pt R) (A : Nat → Pt R → Prop) (n : Nat) :=
  Cheap (Error V n (A n) (A (n+1))) (Packs.budget (1:R) n)

theorem direction (complete : Complete R) {V : Nat → Pt R} (d : Dense V)
    (h : ∀ n, Good V A n) : DirectionAE (Paint A) := by
  intro v vu r rp
  obtain ⟨i,u,y⟩ := d v vu r rp
  refine ⟨V i,u,y,?_⟩
  intro e ep
  obtain ⟨n,s⟩ := small complete e ep
  let F (k : Nat) := Error V (n+k) (A (n+k)) (A (n+k+1))
  let a (k : Nat) := 2 * Packs.budget (1:R) (n+k)
  have cover : Cheap (fun x => ∃ k,F k x) (a 0) := by
    apply Cheap.union (a:=a)
    · intro k
      have := positive (show (0:R)<1 by grind) (n+k)
      dsimp [a];grind
    · intro k
      have c : a k - a (k+1) = Packs.budget (1:R) (n+k) := by
        dsimp [a]
        rw [← Nat.add_assoc,Packs.budget];grind
      rw [c]
      exact h (n+k)
  apply cover.less _ s
  intro x b
  apply Classical.byContradiction
  intro no
  apply legal (A:=A) (v:=V i) (x:=x) _ b
  obtain ⟨l,hl⟩ := inner_tail complete x
  refine ⟨l+i+n,?_⟩
  intro k hk
  apply Classical.byContradiction
  intro fail
  apply no
  refine ⟨k-n,?_⟩
  dsimp [F]
  rw [Nat.add_sub_of_le (show n≤k by omega)]
  exact ⟨hl k (by omega),i,by omega,fail⟩

/-- Nested finite Boolean tables of color predicates. Each row must be open.
After diagonalization a row can be taken from a different finite table. -/
structure Table (R : Type) [Field R] [LinearOrder R] where
  color : (Nat → Bool) → Nat → Pt R → Prop
  op : ∀ b n,Baire.Open (color b n)
  support : ∀ n,∃ l : List Nat,∀ b c,(∀ i∈l,b i=c i) → color b n=color c n

theorem impossible (complete : Complete R) {V : Nat → Pt R} (d : Dense V)
    (T : Table R) (prefixes : ∀ N,∃ b,∀ n<N, Good V (T.color b) n) : False := by
  let r (t n : Nat) := Classical.choose (prefixes n) t
  obtain ⟨m⟩ := Charge.diagonal r id (fun t => ⟨t,rfl⟩)
  have gs (n : Nat) : Good V (T.color m.value) n := by
    apply m.transfer (p:=fun b => Good V (T.color b) n)
    · obtain ⟨l,s⟩ := T.support n
      obtain ⟨l',s'⟩ := T.support (n+1)
      refine ⟨l++l',?_⟩
      intro b c eq h
      unfold Good at h ⊢
      rw [← s b c (fun i k => eq i (List.mem_append.mpr (.inl k))),
          ← s' b c (fun i k => eq i (List.mem_append.mpr (.inr k)))]
      exact h
    · refine ⟨n+1,?_⟩
      intro k hk
      exact Classical.choose_spec (prefixes k) n hk
  exact no_borel_ae complete (borel (T.op m.value)) (direction complete d gs)

end Limit
end Erdos188.Repair.Sample

-- SampleNet.lean
namespace Erdos188.Repair.Sample
open Mixed Mixed.Coordinates Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
namespace Net
variable {D : Pt R → Prop} {x y z w v : Pt R} {d r t s : R} {L : List (Pt R)}

def DensePlane (D : Pt R → Prop) := ∀ x : Pt R, ∀ r : R,0<r → ∃ y,D y ∧ Box x r y

def Separated (r : R) (L : List (Pt R)) :=
  L.Pairwise (fun x y => ¬Box x (2*r) y)

def shift (x y : Pt R) : Pt R := (y.1-x.1,y.2-x.2)

def cores (x : Pt R) (r : R) (L : List (Pt R)) : List (Tile R) :=
  L.map (fun y => (shift x y,r))

theorem translate_cores (p : 0<r) (S : Separated r L)
    (u : ∀ y∈L, Box x t y) : Packing.Packed (t+r) (cores x r L) := by
  induction L with
  | nil => trivial
  | cons a L ih =>
    obtain ⟨h,k⟩ := List.pairwise_cons.mp S
    have b := u a (by simp)
    refine ⟨?_,?_,ih k (fun y m => u _ (List.mem_cons_of_mem _ m))⟩
    · dsimp [Packing.Fits,shift,Area.fst,Area.snd]
      unfold Box Within at b
      grind
    · rintro v e ⟨y,m,f⟩
      obtain ⟨z,o,rfl⟩ := List.mem_map.mp m
      apply h _ o
      dsimp [shift,Box,Within] at e f ⊢
      grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem cost_cores (x : Pt R) (r : R) (L : List (Pt R)) :
    cost (cores x r L) = (L.length:R)*r^2 := by
  induction L with
  | nil => simp only [cores,List.map_nil,cost,List.length_nil,Erdos188.OrderFacts.rule_natCast_zero];grind
  | cons y L h =>
    change r^2+cost (cores x r L) = _
    rw [h,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ];grind

theorem bound (rp : 0<r) (tp : 0<t) (S : Separated r L)
    (u : ∀ y∈L, Box x t y) :
    (L.length:R)*r^2 ≤ (t+r)^2 := by
  have k := Packing.bound (by grind : 0<t+r) (translate_cores rp S u)
  rw [cost_cores] at k
  exact k

def Reach (r t : R) (L : List (Pt R)) :=
  ∀ x,Box (0,0) t x → ∃ y ∈ L,Box y (4*r) x

theorem net (complete : Complete R) (dense : DensePlane D)
    (rp : 0<r) (tp : 0<t) :
    ∃ L, (∀ y∈L,D y) ∧ Separated r L ∧ (∀ y∈L,Box (0,0) (t+r) y) ∧ Reach r t L := by
  apply Classical.byContradiction
  intro no
  have grow (n : Nat) : ∃ L : List (Pt R), L.length=n ∧
      (∀ y∈L,D y) ∧ Separated r L ∧ (∀ y∈L,Box (0,0) (t+r) y) := by
    induction n with
    | zero => exact ⟨[],rfl,by simp,by simp [Separated],by simp⟩
    | succ n ih =>
      obtain ⟨M,me,h,s,b⟩ := ih
      have bad : ∃ x, Box (0,0) t x ∧ ∀ y∈M, ¬ Box y (4*r) x := by
        apply Classical.byContradiction
        exact fun f => no ⟨M,h,s,b,fun x e => Classical.byContradiction
          (fun l => f ⟨x,e,fun y m k => l ⟨y,m,k⟩⟩)⟩
      obtain ⟨x,hx,far⟩ := bad
      obtain ⟨a,da,near⟩ := dense x _ rp
      refine ⟨a::M,by simp [me],?_,List.pairwise_cons.mpr ⟨?_,s⟩,?_⟩
      · intro y m
        rcases List.mem_cons.mp m with e|e
        · exact e.symm ▸ da
        · exact h _ e
      · intro y m u
        exact far y m ((u.reverse.join near.reverse).enlarge (by grind))
      · intro y m
        rcases List.mem_cons.mp m with e|e
        · exact e.symm ▸ hx.join near
        · exact b _ e
  have p := Erdos188.OrderFacts.rule_sq_pos (by grind : r≠0)
  obtain ⟨m,h⟩ := arch complete ((t+r+r)^2*(r^2)⁻¹)
  obtain ⟨M,u,_,s,b⟩ := grow m
  have costM := bound rp (by grind : 0<t+r) s b
  rw [u] at costM
  have l := (Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul _ _ p).mp h
  grind

structure Grid (D : Pt R → Prop) (n : Nat) where
  pts : List (Pt R)
  r : R
  pos : 0<r
  small : r ≤ 1
  realm : ∀ z ∈ pts, D z
  sep : Separated r pts
  wide : (pts.length:R) * r^2 ≤ ((n:R)+22)^2
  reach : Reach r ((n:R)+20) pts

theorem grid (complete : Complete R) (dense : DensePlane D) (n : Nat)
    (rp : 0 < r) (ru : r ≤ 1) : ∃ g : Grid D n, g.r = r := by
  have ge := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n)
  obtain ⟨M,m,s,b,c⟩ := net complete dense rp (show 0<(n:R)+20 by grind)
  refine ⟨⟨M,r,rp,ru,m,s,?_,c⟩,rfl⟩
  have u (z) (h : z∈M) := (b _ h).enlarge (show (n:R)+20+r ≤ (n:R)+22-r by grind)
  have l := bound rp (by grind : 0<(n:R)+22-r) s u
  rwa [show (n:R)+22-r+r = (n:R)+22 by grind] at l

noncomputable def near (x : Pt R) (t : R) (L : List (Pt R)) := by
  classical
  exact L.filter (fun y => decide (Box x t y))

omit [IsStrictOrderedRing R] in
theorem near_iff : y∈near x t L ↔ y∈L ∧ Box x t y := by
  classical
  simp [near]

theorem local_bound {n : Nat} (g : Grid D n) (x : Pt R) (le : g.r ≤ r) :
    ((near x (16*r) g.pts).length:R) * g.r^2 ≤ (17*r)^2 := by
  have gp := g.pos
  have s : Separated g.r (near x (16*r) g.pts) := List.Pairwise.filter _ g.sep
  have b (z) (h : z∈near x (16*r) g.pts) :=
    (near_iff.mp h).2.enlarge (show 16*r ≤ 17*r-g.r by grind)
  have l := bound gp (by grind : 0<17*r-g.r) s b
  rwa [show 17*r-g.r+g.r = 17*r by grind] at l

def colored (r : R) (L : List (Pt R)) (U : Pt R → Prop) (x : Pt R) :=
  ∃ z ∈ L, U z ∧ Box z (8*r) x

theorem colored_open (r : R) (L : List (Pt R)) (U : Pt R → Prop) :
    Baire.Open (colored r L U) := by
  rintro x ⟨z,m,u,k⟩
  have k₁ := k.1
  have k₂ := k.2
  unfold Within at k₁ k₂
  obtain ⟨s,e,s₁,s₂⟩ := cutoff (show 0<x.1-(z.1-8*r) by grind)
    (show 0<z.1+8*r-x.1 by grind)
  obtain ⟨t,f,t₁,t₂⟩ := cutoff (show 0<x.2-(z.2-8*r) by grind)
    (show 0<z.2+8*r-x.2 by grind)
  obtain ⟨j,jp,g,h⟩ := cutoff e f
  refine ⟨j,jp,?_⟩
  intro y a b
  refine ⟨z,m,u,?_⟩
  unfold Box Within
  unfold Within at a b
  grind

def gap (R : Type) [Field R] (n : Nat) := Packs.budget (1/64:R) n
def cut (R : Type) [Field R] (n : Nat) := (1/32:R)+2*gap R n

theorem gap_pos (n : Nat) : 0<gap R n := positive (by grind) n

theorem gap_le (n : Nat) : gap R n ≤ 1/64 := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n h =>
    unfold gap at *
    rw [Packs.budget];grind

theorem cut_le (n : Nat) : cut R n ≤ 1/16 := by
  have := gap_le (R:=R) n
  unfold cut; grind

theorem cut_pos (n : Nat) : 1/32 ≤ cut R n := by
  have := gap_pos (R:=R) n
  unfold cut;grind

theorem cut_step (n : Nat) : cut R (n+1)=cut R n-gap R n := by
  unfold cut gap
  rw [Packs.budget]
  grind

variable {G : ∀ n,Grid D n} {n m : Nat}

noncomputable def key (G : ∀ n,Grid D n) (n : Nat) (x : Pt R) := by
  classical
  exact CompactTests.pair n ((G n).pts.idxOf x)

omit [IsStrictOrderedRing R] in
theorem key_inj (a : x ∈ (G n).pts) (b : y ∈ (G m).pts) (e : key G n x=key G m y) :
    n=m ∧ x=y := by
  classical
  obtain ⟨rfl,k⟩ := CompactTests.pair_inj e
  have i := List.idxOf_lt_length_iff.mpr a
  have j := List.idxOf_lt_length_iff.mpr b
  have q := List.getElem_idxOf i
  simp only [k] at q
  exact ⟨rfl,q.symm.trans (List.getElem_idxOf j)⟩

def table (G : ∀ n,Grid D n) : Limit.Table R where
  color b n := colored (G n).r (G n).pts (fun x => b (key G n x)=true)
  op _ _ := colored_open _ _ _
  support n := by
    refine ⟨(G n).pts.map (key G n),?_⟩
    intro b c e
    funext x
    apply propext
    constructor
    · rintro ⟨z,h,m,p⟩
      exact ⟨z,h,(e _ (List.mem_map.mpr ⟨z,h,rfl⟩)).symm.trans m,p⟩
    · rintro ⟨z,h,m,p⟩
      exact ⟨z,h,(e _ (List.mem_map.mpr ⟨z,h,rfl⟩)).trans m,p⟩

def row (G : ∀ n,Grid D n) (f : Pt R → R) (n : Nat) :=
  colored (G n).r (G n).pts (fun x => cut R n ≤ f x)

theorem encode (G : ∀ n,Grid D n) (f : Pt R → R) :
    ∃ b,(table G).color b = row G f := by
  classical
  let p (i : Nat) := ∃ m,∃z∈(G m).pts, key G m z=i ∧ cut R m ≤ f z
  refine ⟨fun i => decide (p i),?_⟩
  funext n x
  apply propext
  constructor
  · rintro ⟨z,h,e,q⟩
    obtain ⟨m,y,k,hk,u⟩ := of_decide_eq_true e
    obtain ⟨rfl,rfl⟩ := key_inj k h hk
    exact ⟨y,h,u,q⟩
  · rintro ⟨z,h,e,q⟩
    exact ⟨z,h,decide_eq_true ⟨n,z,h,rfl,e⟩,q⟩

end Net
end Erdos188.Repair.Sample

-- SampleDirections.lean
namespace Erdos188.Repair.Sample.Smooth
open Mixed Mixed.Coordinates

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {D : Pt R → Prop} {x y z v : Pt R} {s t r ε δ c : R}

variable {F : R→Prop}

/-- The plane contains the coordinate pairs from a scalar subfield.
Only closure under arithmetic is needed for density and directions. -/
structure Plane (F : R→Prop) (D : Pt R→Prop) : Prop where
  nat : ∀ i : Nat,F (i:R)
  add : ∀ x y,F x→F y→F (x+y)
  sub : ∀ x y,F x→F y→F (x-y)
  mul : ∀ x y,F x→F y→F (x*y)
  inv : ∀ x,F x→x≠0→F (x⁻¹)
  point : ∀ x y,F x→F y→D (x,y)

theorem floor0 (complete : Complete R) (x : R) :
    ∃ a b : Nat, (a:R)-(b:R) ≤ x ∧ x < (a:R)-(b:R)+1 := by
  obtain ⟨b,nb⟩ := arch complete (-x)
  obtain ⟨n,big⟩ := arch complete (x+(b:R))
  have pos : 0≤x+(b:R) := by grind
  have h (n : Nat) (p : x+(b:R)<(n:R)) : ∃ a : Nat,
      (a:R)≤x+(b:R) ∧ x+(b:R)<(a:R)+1 := by
    induction n with
    | zero => rw [Erdos188.OrderFacts.rule_natCast_zero] at p;grind
    | succ n ih =>
      rw [Erdos188.OrderFacts.rule_natCast_succ] at p
      by_cases q : x+(b:R)<(n:R)
      · exact ih q
      · exact ⟨n,by grind,p⟩
  obtain ⟨a,r,k⟩ := h n big
  exact ⟨a,b,by grind⟩

def rat (R : Type) [Field R] (a b n : Nat) : R :=
  ((a:R)-(b:R))*((n:R)+1)⁻¹

theorem Plane.rat_mem (h : Plane F D) (a b n : Nat) : F (rat R a b n) := by
  have f1 : F 1 := by simpa only [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero,
    (show (0:R)+1=1 by grind)] using h.nat (Nat.succ 0)
  have p : 0<(n:R)+1 := by have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n);grind
  exact h.mul _ _ (h.sub _ _ (h.nat a) (h.nat b)) (h.inv _ (h.add _ _ (h.nat n) f1) (by grind))

theorem rat_dense (complete : Complete R) (x : R) (rp : 0<r) :
    ∃ a b n : Nat,Within r x (rat R a b n) := by
  obtain ⟨n,p⟩ := arch complete r⁻¹
  have t : 0<(n:R)+1 := by have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n);grind
  obtain ⟨a,b,g,k⟩ := floor0 complete (x*((n:R)+1))
  have w := Erdos188.OrderFacts.rule_mul_lt_mul_of_pos_right (show r⁻¹<(n:R)+1 by grind) rp
  have eq : r⁻¹*r=1 := by grind
  rw [eq] at w
  refine ⟨a,b,n,?_⟩
  unfold Within rat
  rw [Erdos188.OrderFacts.rule_lt_mul_inv_iff_mul_lt _ _ t, Erdos188.OrderFacts.rule_mul_inv_lt_iff_lt_mul _ _ t]
  grind

theorem Plane.dense (h : Plane F D) (complete : Complete R) : Net.DensePlane D := by
  intro x r rp
  obtain ⟨a,b,n,f⟩ := rat_dense complete x.1 rp
  obtain ⟨c,d,m,g⟩ := rat_dense complete x.2 rp
  exact ⟨_,h.point _ _ (h.rat_mem a b n) (h.rat_mem c d m),f,g⟩

def chart (t : R) : Pt R := ((1-t^2)*(1+t^2)⁻¹,2*t*(1+t^2)⁻¹)

theorem chart_unit (t : R) : norm2 (chart t)=1 := by
  have e : chart t=spin (1,0) t := by
    dsimp [chart,spin];exact Prod.ext (by dsimp;grind) (by dsimp;grind)
  rw [e];exact spin_unit _ (by dsimp [norm2];grind) _

theorem chart_onto (u : norm2 v=1) (h : v.1 ≠ -1) : ∃ t,chart t=v := by
  let t := v.2*(1+v.1)⁻¹
  have n : 1+v.1≠0 := by grind
  have p : t*(1+v.1)=v.2 := by unfold t;grind
  have q : t^2*(1+v.1)=1-v.1 := by
    have e : (t^2*(1+v.1)-(1-v.1))*(1+v.1)=0 := by
      have f := congrArg (fun z : R => z^2) p
      unfold norm2 at u
      grind
    have k := (Erdos188.OrderFacts.rule_of_mul_eq_zero e).resolve_right n
    grind
  have z : (1+t^2)*(1+v.1)=2 := by grind
  have b : (1+t^2)*v.2=2*t := by
    calc
      _=(1+t^2)*(t*(1+v.1)) := by rw [p]
      _=t*((1+t^2)*(1+v.1)) := by grind
      _=_ := by rw [z];grind
  have a : (1+t^2)*v.1=1-t^2 := by grind
  have inv := spin_inv t
  refine ⟨t,Prod.ext ?_ ?_⟩
  · dsimp [chart];rw [←a];grind
  · dsimp [chart];rw [←b];grind

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem Plane.cardinal (h : Plane F D) : F 0 ∧ F 1 ∧ F 2 := by
  have a : F 0 := by simpa only [Erdos188.OrderFacts.rule_natCast_zero] using h.nat 0
  have b : F 1 := by simpa only [Erdos188.OrderFacts.rule_natCast_succ,Erdos188.OrderFacts.rule_natCast_zero,
    (show (0:R)+1=1 by grind)] using h.nat (Nat.succ 0)
  exact ⟨a,b,by rw [show (2:R)=1+1 by grind];exact h.add _ _ b b⟩

theorem Plane.chart_mem (h : Plane F D) (ft : F t) : D (chart t) := by
  obtain ⟨_,o,k⟩ := h.cardinal
  have sq : F (t^2) := by rw [Erdos188.OrderFacts.rule_pow_two];exact h.mul _ _ ft ft
  have inv := h.inv (1+t^2) (h.add _ _ o sq) (by have : 0≤t^2 := Erdos188.OrderFacts.rule_sq_nonneg;grind)
  exact h.point _ _ (h.mul _ _ (h.sub _ _ o sq) inv) (h.mul _ _ (h.mul _ _ k ft) inv)

theorem chart_close (complete : Complete R) (t : R) (p : 0<r) :
    ∃ a b n : Nat,Box (chart t) r (chart (rat R a b n)) := by
  let d := basicScale complete
  let select (i : Nat) := rat_dense complete t (d.pos i)
  let a i := Classical.choose (select i)
  let b i := Classical.choose (Classical.choose_spec (select i))
  let n i := Classical.choose (Classical.choose_spec (Classical.choose_spec (select i)))
  let f i := rat R (a i) (b i) (n i)
  have q (i : Nat) : Within (d.val i) t (f i) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (select i)))
  have l : Lim f t := by
    intro ε e
    apply (d.null ε e).map
    intro i h
    exact (q i).widen (by grind)
  have j := ((Lim.const 1).add l.square).inv
    (by have : 0≤t^2 := Erdos188.OrderFacts.rule_sq_nonneg;grind)
  have c := ((Lim.const 1).sub l.square).mul j
  have y := ((Lim.const 2).mul l).mul j
  obtain ⟨i,u,w⟩ := ((c r p).both (y r p)).pick
  exact ⟨a i,b i,n i,u,w⟩

theorem decoder : ∃ decode : Nat → Nat × Nat,∀ i j, decode (CompactTests.pair i j)=(i,j) := by
  classical
  have aux (k : Nat) : ∃ p : Nat × Nat, ∀ i j, k=CompactTests.pair i j → p=(i,j) := by
    by_cases h : ∃ i j,k=CompactTests.pair i j
    · obtain ⟨a,b,e⟩ := h
      refine ⟨(a,b),?_⟩
      intro i j q
      exact Prod.ext (CompactTests.pair_inj (e.symm.trans q)).1 (CompactTests.pair_inj (e.symm.trans q)).2
    · exact ⟨(0,0),fun i j e=>False.elim (h ⟨i,j,e⟩)⟩
  exact ⟨fun k=>Classical.choose (aux k),fun i j=>Classical.choose_spec (aux _) i j rfl⟩

theorem Plane.directions (h : Plane F D) (complete : Complete R) :
    ∃ V : Nat→Pt R,(∀ i,D (V i) ∧ norm2 (V i)=1) ∧ Limit.Dense V := by
  obtain ⟨f,code⟩ := decoder
  let V : Nat→Pt R
    | 0 => (-1,0)
    | i+1 => chart (rat R (f (f i).1).1 (f (f i).1).2 (f i).2)
  have good (i : Nat) : D (V i) ∧ norm2 (V i)=1 := by
    cases i with
    | zero =>
      obtain ⟨o,k,_⟩ := h.cardinal
      have fneg : F (-1) := by rw [show (-1:R)=0-1 by grind];exact h.sub _ _ o k
      exact ⟨h.point _ _ fneg o,by dsimp [V,norm2];grind⟩
    | succ i => exact ⟨h.chart_mem (h.rat_mem _ _ _),chart_unit _⟩
  refine ⟨V,good,?_⟩
  intro v u r p
  by_cases eq : v.1 = -1
  · have l : v.2 = 0 := by
      unfold norm2 at u
      by_cases z : v.2=0
      · exact z
      · have := Erdos188.OrderFacts.rule_sq_pos z;grind
    have vv : V 0 = v := Prod.ext eq.symm l.symm
    exact ⟨0,(good 0).2,by rw [vv];exact Box.same _ p⟩
  obtain ⟨t,w⟩ := chart_onto u eq
  obtain ⟨a,b,n,m⟩ := chart_close complete t p
  let i := CompactTests.pair (CompactTests.pair a b) n
  refine ⟨i+1,(good (i+1)).2,?_⟩
  dsimp only [V,i]
  rw [code]
  dsimp only
  rw [code,←w]
  exact m


omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem plane_base (B : Radius.Base F) : Plane F (Radius.D F) :=
  ⟨B.nat,fun _ _=>B.add,fun _ _=>B.sub,fun _ _=>B.mul,fun _=>B.inv,
   fun _ _ u v=>⟨u,v⟩⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem additive_base (B : Radius.Base F) : ∀ x y,Radius.D F x→Radius.D F y→Radius.D F (sh x y) :=
  fun _ _ u v => ⟨B.add u.1 v.1,B.add u.2 v.2⟩

theorem base_dense (B : Radius.Base F) (complete : Complete R) : Net.DensePlane (Radius.D F) :=
  (plane_base B).dense complete

theorem base_directions (B : Radius.Base F) (complete : Complete R) :
    ∃ V : Nat→Pt R,(∀ i,Radius.D F (V i) ∧ norm2 (V i)=1) ∧ Limit.Dense V :=
  (plane_base B).directions complete

theorem base_approximation {G : Type} {M : Mean G R} {X : G→Pt R→R}
    (B : Radius.Base F) (complete : Complete R) (law : Law (Radius.D F) M X c) :
    Approximation (Radius.D F) :=
  law.approximation complete (additive_base B) (base_dense B complete)

end Erdos188.Repair.Sample.Smooth

-- SampleInvoice.lean
namespace Erdos188.Repair.Sample
open Mixed Mixed.Coordinates Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
namespace Invoice
variable {D : Pt R → Prop} {x y z w v : Pt R} {δ : R → R}
  {a b r e t : R} {X Y : List (Pt R)} {L : List (Pt R → R)}

variable {α : Type} {l : List α} {p q : α → R}

theorem plusPay (u : Pay l p a) (w : Pay l q b) :
    Pay l (fun f => p f + q f) (a+b) := by
  have k (L : List α) : total L (fun f => p f + q f) = total L p + total L q := by
    induction L with
    | nil => dsimp [total];grind
    | cons _ _ h => rw [total,total,total,h];grind
  unfold Pay at *
  rw [k]
  grind

theorem mulPay (u : Pay l p a) (r0 : 0 ≤ r) :
    Pay l (fun f => r * p f) (r*a) := by
  have k (L : List α) : total L (fun f => r * p f) = r * total L p := by
    induction L with
    | nil => dsimp [total];grind
    | cons _ _ h => rw [total,total,h];grind
  unfold Pay at *
  rw [k]
  exact Std.le_trans (Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left u r0) (by grind)

theorem incPay (u : Pay l p a) (le : a ≤ b) : Pay l p b :=
  Std.le_trans u (Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left le Erdos188.OrderFacts.rule_natCast_nonneg)

theorem zeroPay (l : List α) : Pay l (fun _ => (0:R)) 0 := by
  unfold Pay
  induction l with
  | nil => dsimp [total];grind
  | cons x l h => rw [total];grind

theorem samplePay (u : Pay l p a) (ne : l≠[]) : ∃ x ∈ l,p x ≤ a := by
  apply Classical.byContradiction
  intro no
  have small : (l.length:R)*a < total l p := by
    clear u
    induction l with
    | nil => contradiction
    | cons x l h =>
      have px : a < p x := by
        have b : ¬p x≤a := fun e => no ⟨x,by simp,e⟩
        grind
      rw [total,List.length_cons,Erdos188.OrderFacts.rule_natCast_succ]
      by_cases z : l=[]
      · subst l
        rw [total,List.length_nil,Erdos188.OrderFacts.rule_natCast_zero];grind
      have := h z (fun ⟨y,m,d⟩ => no ⟨y,List.mem_cons_of_mem _ m,d⟩)
      grind
  unfold Pay at u
  grind

omit [IsStrictOrderedRing R] in
theorem smaller (m : Model D δ e Y L) (s : ∀ z∈X,z∈Y) : Model D δ e X L :=
  ⟨m.1,m.2.1,m.2.2.1,fun x h v k => m.2.2.2.1 x (s _ h) v (s _ k),
    fun x h y k => m.2.2.2.2 x (s _ h) y (s _ k)⟩

abbrev Event (R : Type) := (Pt R → R) → Pt R → Prop

def Bill (D : Pt R → Prop) (δ : R → R) (e : R) (E : Event R) (a : R) :=
  ∃ X : List (Pt R),∀ t : R,0<t → t≤e → ∀ L, Model D δ t X L →
    ∃ c : (Pt R → R) → R, Pay L c a ∧ ∀ f∈L,0 ≤ c f ∧ Cheap (E f) (c f)

variable {E F : Event R}

theorem Bill.relax (h : Bill D δ e E a)
    (sub : ∀ f x,F f x → E f x) (inc : a ≤ b) : Bill D δ e F b := by
  obtain ⟨X,h⟩ := h
  refine ⟨X,?_⟩
  intro t p l L m
  obtain ⟨c,b,v⟩ := h t p l L m
  refine ⟨c,incPay b inc,?_⟩
  intro f w
  exact ⟨(v _ w).1,(v _ w).2.less (sub f) (Std.le_refl _)⟩

theorem Bill.sum (h : Bill D δ e E a) (k : Bill D δ e F b) :
    Bill D δ e (fun f x=>E f x ∨ F f x) (a+b) := by
  obtain ⟨X,h⟩ := h
  obtain ⟨Y,k⟩ := k
  refine ⟨X++Y,?_⟩
  intro t p l L m
  obtain ⟨c,b,v⟩ := h t p l L (smaller m (fun x i => List.mem_append.mpr (.inl i)))
  obtain ⟨d,u,w⟩ := k t p l L (smaller m (fun x i => List.mem_append.mpr (.inr i)))
  refine ⟨_,plusPay b u,?_⟩
  intro f z
  obtain ⟨c0,cost⟩ := v _ z
  obtain ⟨d0,fee⟩ := w _ z
  exact ⟨by grind,cost.join fee⟩

theorem Bill.each {H : α → Event R} (l : List α)
    (h : ∀ i∈l,Bill D δ e (H i) a) :
    Bill D δ e (fun f x=>∃i∈l,H i f x) ((l.length:R)*a) := by
  induction l with
  | nil =>
    rw [List.length_nil,Erdos188.OrderFacts.rule_natCast_zero,show (0:R)*a=0 by grind]
    refine ⟨[],fun _ _ _ L _ => ⟨_,zeroPay L,?_⟩⟩
    exact fun _ _ => ⟨Std.le_refl _,Cheap.empty (by simp) (Std.le_refl _)⟩
  | cons x l ih =>
    have y := ih (fun i m => h _ (List.mem_cons_of_mem _ m))
    apply ((h x (by simp)).sum y).relax
    · rintro f z ⟨i,m,u⟩
      rcases List.mem_cons.mp m with w|w
      · subst i; exact .inl u
      · exact .inr ⟨i,w,u⟩
    · rw [List.length_cons,Erdos188.OrderFacts.rule_natCast_succ];grind

/-- One bad comparison. Charge an entire square if its loss reaches a
threshold. No joint independence among any two tests is required. -/
theorem mark {loss : (Pt R → R) → R} (tp : 0<t) (X : List (Pt R))
    (test : ∀ a : R,0<a → a≤e → ∀ L, Model D δ a X L →
        Pay L loss e ∧ ∀ f∈L,0 ≤ loss f) (y : Pt R) (r : R) :
    Bill D δ e (fun f x => Box y r x ∧ t ≤ loss f) (r^2 * (e*t⁻¹)) := by
  refine ⟨X,?_⟩
  intro a p k L m
  obtain ⟨h,u⟩ := test a p k L m
  have t0 := Erdos188.OrderFacts.rule_inv_pos_iff.mpr tp
  have r0 : 0 ≤ r^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have n := Erdos188.OrderFacts.rule_mul_nonneg r0 (Std.le_of_lt t0)
  have rate := mulPay h n
  refine ⟨_,incPay rate (by grind),?_⟩
  intro f v
  have q := Erdos188.OrderFacts.rule_mul_nonneg n (u f v)
  refine ⟨q,?_⟩
  by_cases isBad : t ≤ loss f
  · have cap := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left isBad n
    have j : r^2 * t⁻¹ * t = r^2 := by grind
    rw [j] at cap
    refine ⟨fun _ => [(y,r)],?_,fun _ _ _ _ g => g,?_⟩
    · intro _
      dsimp [cost];grind
    · exact fun x hx => ⟨0,(y,r),by simp,hx.1⟩
  · exact Cheap.empty (fun _ h => isBad h.2) q

theorem Bill.times (n : Nat) {H : Nat → Event R}
    (h : ∀ i<n,Bill D δ e (H i) a) :
    Bill D δ e (fun f x=>∃i<n,H i f x) ((n:R)*a) := by
  simpa only [List.mem_range,List.length_range] using
    (Bill.each (D:=D) (δ:=δ) (e:=e) (a:=a) (H:=H) (List.range n)
      (fun i m => h i (List.mem_range.mp m)))

theorem absorb {n : Nat} {p : (Pt R → R) → R} (h : Pay L p (a*Packs.budget (1:R) n))
    : Pay L (fun f => (Packs.budget (1:R) n)⁻¹*p f) a := by
  have g := positive (show (0:R)<1 by grind) n
  have k := Erdos188.OrderFacts.rule_inv_pos_iff.mpr g
  have z := mulPay h (Std.le_of_lt k)
  rwa [show (Packs.budget (1:R) n)⁻¹ * (a * Packs.budget (1:R) n) = a by grind] at z

theorem Bill.weaken (h : Bill D δ e E a)
    (sub : ∀ {t X L},Model D δ t X L → ∀ f ∈ L,∀ x,F f x → E f x)
    (inc : a ≤ b) : Bill D δ e F b := by
  obtain ⟨X,h⟩ := h
  refine ⟨X,?_⟩
  intro t p l L m
  obtain ⟨c,w,v⟩ := h t p l L m
  refine ⟨c,incPay w inc,?_⟩
  intro f k
  exact ⟨(v _ k).1,(v _ k).2.less (sub m _ k) (Std.le_refl _)⟩

def mass (R : Type) [Field R] (n : Nat) := Packs.budget (1:R) (n+1) * Packs.budget (1:R) n

def ChargeInvoice (D : Pt R → Prop) (δ : R → R) (E : Nat → Event R) (N : Nat) :=
  ∃ e : R,0<e ∧ ∃ X : List (Pt R),∀ t:R,0<t → t≤e → ∀ L, Model D δ t X L →
    ∃ c : (Pt R → R) → R, Pay L c (1-Packs.budget (1:R) N) ∧
      ∀ f∈L,0 ≤ c f ∧ (c f ≤ 1 → ∀n<N,Cheap (E n f) (Packs.budget (1:R) n))

theorem initial {tests : Nat → Event R} (bills : ∀ n, ∃ e,0<e ∧ Bill D δ e (tests n) (mass R n))
    (N : Nat) : ChargeInvoice D δ tests N := by
  induction N with
  | zero =>
    refine ⟨1,by grind,[],?_⟩
    intro _ _ _ L _
    rw [Packs.budget,show (1:R)-1=0 by grind]
    exact ⟨_,zeroPay L,fun f _=>⟨Std.le_refl _,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩⟩
  | succ n ih =>
    obtain ⟨e,p,X,run⟩ := ih
    obtain ⟨d,q,Y,act⟩ := bills n
    obtain ⟨a,ap,u,v⟩ := cutoff p q
    refine ⟨a,ap,X++Y,?_⟩
    intro t tp ta L m
    obtain ⟨c,C,cover⟩ := run t tp (Std.le_trans ta u) L
      (smaller m (fun _ h => List.mem_append.mpr (.inl h)))
    obtain ⟨w,W,one⟩ := act t tp (Std.le_trans ta v) L
      (smaller m (fun _ h => List.mem_append.mpr (.inr h)))
    have A := plusPay C (absorb (n:=n) (a:=Packs.budget (1:R) (n+1)) W)
    rw [show 1-Packs.budget (1:R) n + Packs.budget (1:R) (n+1) =
        1-Packs.budget (1:R) (n+1) by rw [Packs.budget];grind] at A
    refine ⟨_,A,?_⟩
    intro f h
    obtain ⟨cp,cc⟩ := cover _ h
    obtain ⟨wp,wc⟩ := one _ h
    have bp := positive (show (0:R)<1 by grind) n
    have ip := Erdos188.OrderFacts.rule_inv_pos_iff.mpr bp
    have p0 := Erdos188.OrderFacts.rule_mul_nonneg (Std.le_of_lt ip) wp
    refine ⟨by grind,?_⟩
    intro sm k kl
    by_cases kn : k=n
    · subst k
      have le : (Packs.budget (1:R) n)⁻¹ * w f ≤ 1 := by grind
      have g := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left le (Std.le_of_lt bp)
      rw [show Packs.budget (1:R) n * ((Packs.budget (1:R) n)⁻¹ * w f) = w f by grind] at g
      exact wc.less (fun _ z => z) (by grind)
    exact cc (by grind) _ (by omega)

theorem select {tests : Nat → Event R}
    (models : ∀ e:R,0<e → ∀ X,∃ L,Model D δ e X L)
    (bills : ∀ n, ∃ e,0<e ∧ Bill D δ e (tests n) (mass R n)) (N : Nat) :
    ∃ f,∀n<N,Cheap (tests n f) (Packs.budget (1:R) n) := by
  obtain ⟨e,ep,X,k⟩ := initial bills N
  obtain ⟨L,m⟩ := models e ep X
  obtain ⟨c,u,v⟩ := k e ep (Std.le_refl _) L m
  obtain ⟨f,h,w⟩ := samplePay u m.1
  have := positive (show (0:R)<1 by grind) N
  exact ⟨f,(v _ h).2 (by grind)⟩

end Invoice
end Erdos188.Repair.Sample

-- SampleStage.lean
namespace Erdos188.Repair.Sample
open Mixed Mixed.Coordinates Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
namespace Sweep
open Net Invoice
variable {D : Pt R → Prop} {x y z w v : Pt R} {δ : R → R}
  {a b r e t : R} {X : List (Pt R)} {L : List (Pt R → R)}
  {n m j : Nat} {V : Nat → Pt R} {G : ∀ n,Grid D n}

def AddClosed (D : Pt R → Prop) := ∀ x y : Pt R,D x → D y → D (x.1+y.1,x.2+y.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem realm (cl : AddClosed D) (d : D z) (u : D v) (j : Nat) : D (window z v j) := by
  induction j with
  | zero =>
    rwa [show window z v 0=z by apply Prod.ext <;> dsimp [window] <;> rw [Erdos188.OrderFacts.rule_natCast_zero] <;> grind]
  | succ j h =>
    have eq : window z v (j+1)=((window z v j).1+v.1,(window z v j).2+v.2) := by
      apply Prod.ext <;> dsimp [window] <;> rw [Erdos188.OrderFacts.rule_natCast_succ] <;> grind
    rw [eq];exact cl _ _ h u

def back (v : Pt R) (j : Nat) (y : Pt R) : Pt R :=
  (y.1-(j:R)*v.1,y.2-(j:R)*v.2)

theorem moved (j : Nat) (h : Box z r x) (v : Pt R) :
    Box (window z v j) r (window x v j) := by
  dsimp [Box,Within,window] at *;grind

theorem reversed (j : Nat) (h : Box y r (window x v j)) :
    Box (back v j y) r x := by
  dsimp [Box,Within,window,back] at *;grind

def Compare (t r : R) (g : Grid D m) (z v : Pt R) (j : Nat) : Event R :=
  fun f x => ∃ y∈near z (16*r) g.pts, Box (back v j y) (8*g.r) x ∧ t ≤ (f z-f y)^2

theorem compare_bound (g : Grid D m) (h : g.r ≤ r) (z v : Pt R) (j : Nat) (dz : D z)
    (ep : 0<e) (tp : 0<t) (slack : 16*r ≤ δ e) :
    Bill D δ e (Compare t r g z v j) ((17*r)^2 * (64*(e*t⁻¹))) := by
  let F (y : Pt R) : Event R := fun f x => Box (back v j y) (8*g.r) x ∧ t ≤ (f z-f y)^2
  have step (y : Pt R) (k : y∈near z (16*r) g.pts) :
      Bill D δ e (F y) ((8*g.r)^2*(e*t⁻¹)) := by
    obtain ⟨m,u⟩ := near_iff.mp k
    apply mark (loss:=fun f => (f z-f y)^2) tp [z,y] _ (back v j y) (8*g.r)
    intro a _ l L M
    exact ⟨M.2.2.2.2 z (by simp) y (by simp) dz (g.realm _ m) e l (u.enlarge slack),
      fun _ _ => Erdos188.OrderFacts.rule_sq_nonneg⟩
  apply (Bill.each _ step).relax (fun _ _ k => k)
  have k := local_bound g z h
  have p : 0 < 64*(e*t⁻¹) := by
    have := Erdos188.OrderFacts.rule_mul_pos ep (Erdos188.OrderFacts.rule_inv_pos_iff.mpr tp)
    grind
  have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right k (Std.le_of_lt p)
  grind

def Collide (t r : R) (z v : Pt R) : Event R :=
  fun f x => Box z (8*r) x ∧ t ≤ f z * f (window z v 1)

theorem collision_bound (cl : AddClosed D) (d : D z) (u : D v) (vu : norm2 v=1)
    (tp : 0<t) (r e : R) :
    Bill D δ e (Collide t r z v) ((8*r)^2 * (e*t⁻¹)) := by
  apply mark (loss:=fun f => f z * f (window z v 1)) tp [z,v] _ z (8*r)
  intro a _ l L M
  refine ⟨incPay (M.2.2.2.1 z (by simp) v (by simp) d u vu) l,?_⟩
  intro f y
  exact Erdos188.OrderFacts.rule_mul_nonneg (M.2.1 _ y _ d).1 (M.2.1 _ y _ (realm cl d u 1)).1

def Watch (G : ∀ n,Grid D n) (n : Nat) (t : R) (z v : Pt R) : Event R :=
  fun f x => Collide t (G n).r z v f x ∨ ∃ j<8,
    Compare t (G n).r (G n) (window z v j) v j f x ∨
    Compare t (G n).r (G (n+1)) z v j f x

def slope (e t : R) := 296000*(e*t⁻¹)

theorem slope_pos (ep : 0<e) (tp : 0<t) : 0 < slope e t := by
  have := Erdos188.OrderFacts.rule_mul_pos ep (Erdos188.OrderFacts.rule_inv_pos_iff.mpr tp)
  unfold slope
  grind

theorem watch_bound (cl : AddClosed D) (d : D z) (u : D v) (vu : norm2 v=1)
    (ep : 0<e) (tp : 0<t) (le : (G (n+1)).r ≤ (G n).r) (slack : 16*(G n).r ≤ δ e) :
    Bill D δ e (Watch G n t z v) ((G n).r^2 * slope e t) := by
  let H (j : Nat) : Event R := fun f x =>
    Compare t (G n).r (G n) (window z v j) v j f x ∨
    Compare t (G n).r (G (n+1)) z v j f x
  let rate := (17*(G n).r)^2 * (64*(e*t⁻¹))
  have step (j : Nat) (_ : j<8) : Bill D δ e (H j) (rate+rate) :=
    (compare_bound (G n) (Std.le_refl _) (window z v j) v j (realm cl d u j) ep tp slack).sum
      (compare_bound (G (n+1)) le z v j d ep tp slack)
  have c := collision_bound (δ:=δ) cl d u vu tp (G n).r e
  apply (c.sum (Bill.times 8 step)).relax (fun _ _ k => k)
  dsimp [slope,rate]
  grind

def Alarm (G : ∀ n,Grid D n) (V : Nat → Pt R) (n : Nat) (t : R) : Event R :=
  fun f x => ∃ i<n+1,∃ z∈(G n).pts,Watch G n t z (V i) f x

def area (R : Type) [Field R] (n : Nat) := ((n:R)+1)*((n:R)+22)^2 * 296000

def Directions (D : Pt R → Prop) (V : Nat → Pt R) :=
  ∀ i,D (V i) ∧ norm2 (V i)=1

theorem alarm_bound (cl : AddClosed D) (views : Directions D V)
    (ep : 0<e) (tp : 0<t) (le : (G (n+1)).r ≤ (G n).r) (slack : 16*(G n).r ≤ δ e) :
    Bill D δ e (Alarm G V n t) (area R n * (e*t⁻¹)) := by
  let H (i : Nat) : Event R := fun f x => ∃ z∈(G n).pts,Watch G n t z (V i) f x
  have step (i : Nat) (_ : i<n+1) :
      Bill D δ e (H i) (((n:R)+22)^2 * slope e t) := by
    have one (z) (m : z∈(G n).pts) := watch_bound (G:=G) cl ((G n).realm _ m)
      (views i).1 (views i).2 ep tp le slack
    apply (Bill.each _ one).relax (fun _ _ k => k)
    have := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right (G n).wide (Std.le_of_lt (slope_pos ep tp))
    grind
  apply (Bill.times (n+1) step).relax (fun _ _ k => k)
  rw [Erdos188.OrderFacts.rule_natCast_succ]
  unfold area slope
  grind

theorem position (hx : Limit.Inner n x) (vu : norm2 v=1) (j8 : j<8) :
    Box (0,0) ((n:R)+20) (window x v j) := by
  have axis (a : R) (s : a^2 ≤ 1) : -8 ≤ (j:R)*a ∧ (j:R)*a ≤ 8 := by
    have g : 0 ≤ (1-a)^2 := Erdos188.OrderFacts.rule_sq_nonneg
    have l : 0 ≤ (1+a)^2 := Erdos188.OrderFacts.rule_sq_nonneg
    have c := Erdos188.OrderFacts.rule_natCast_le_natCast_of_le (R:=R) j 8 (by omega)
    have u := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (show -1≤a by grind)
      (Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=j))
    have d := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left (show a≤1 by grind)
      (Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=j))
    grind
  unfold norm2 at vu
  have s : 0 ≤ v.1^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have t : 0 ≤ v.2^2 := Erdos188.OrderFacts.rule_sq_nonneg
  have a := axis v.1 (by grind)
  have b := axis v.2 (by grind)
  dsimp [Limit.Inner,Box,Within,window] at hx ⊢
  grind

theorem next_inside (hx : Limit.Inner n x) (vu : norm2 v=1) (j8 : j<8) :
    Box (0,0) (((n+1:Nat):R)+20) (window x v j) := by
  apply (position hx vu j8).enlarge
  rw [Erdos188.OrderFacts.rule_natCast_succ];grind

theorem lower (p : 0<r) (u : (a-b)^2 < r^2) : a-r < b := by
  apply Classical.byContradiction
  intro no
  have := Erdos188.OrderFacts.rule_mul_nonneg (show 0≤a-b-r by grind) (show 0≤a-b+r by grind)
  grind

variable {f : Pt R → R}

theorem close (g : Grid D m) (h : ¬Compare (gap R n ^ 2) r g z v j f x)
    (y : Pt R) (k : y ∈ g.pts) (b : Box z (16*r) y) (l : Box y (8*g.r) (window x v j)) :
    f z-gap R n < f y ∧ f y-gap R n < f z := by
  have no : ¬gap R n ^ 2 ≤ (f z - f y)^2 :=
    fun u => h ⟨y,near_iff.mpr ⟨k,b⟩,reversed j l,u⟩
  refine ⟨lower (gap_pos n) (by grind),lower (gap_pos n) ?_⟩
  rw [show (f y-f z)^2=(f z-f y)^2 by grind];grind

theorem independent
    (guarded : ∀ z ∈ (G n).pts,¬ Watch G n (gap R n ^ 2) z v f x) :
    ¬(row G f n x ∧ row G f n (window x v 1)) := by
  rintro ⟨⟨z,m,u,h⟩,⟨y,k,a,b⟩⟩
  have no : ¬Compare (gap R n^2) (G n).r (G n) (window z v 1) v 1 f x :=
    fun p => guarded _ m (.inr ⟨1,by decide,.inl p⟩)
  have l := close _ no _ k (((moved 1 h v).join b.reverse).enlarge (by grind)) b
  have up := cut_pos (R:=R) n
  have lo := gap_le (R:=R) n
  have g := gap_pos (R:=R) n
  have d := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_left
    (show gap R n ≤ f (window z v 1) by grind) (Std.le_of_lt g)
  have e := Erdos188.OrderFacts.rule_mul_le_mul_of_nonneg_right
    (show gap R n ≤ f z by grind) (show 0 ≤ f (window z v 1) by grind)
  exact guarded _ m (.inl ⟨h,by grind⟩)

theorem covered (hx : Limit.Inner n x) (vu : norm2 v=1)
    (hits : ∀ z ∈ (G n).pts,∃ j<8, 1/8 ≤ f (window z v j))
    (guarded : ∀ z ∈ (G n).pts,¬ Watch G n (gap R n ^ 2) z v f x) :
    ∃ j<8,row G f n (window x v j) := by
  obtain ⟨z,m,h⟩ := (G n).reach _ (hx.enlarge (by grind))
  obtain ⟨j,j8,d⟩ := hits _ m
  obtain ⟨y,k,b⟩ := (G n).reach _ (position hx vu j8)
  have no : ¬Compare (gap R n^2) (G n).r (G n) (window z v j) v j f x :=
    fun p => guarded _ m (.inr ⟨j,j8,.inl p⟩)
  have rp := (G n).pos
  have l := b.enlarge (show 4*(G n).r ≤ 8*(G n).r by grind)
  have c := close _ no _ k (((moved j h v).join b.reverse).enlarge (by grind)) l
  have up := cut_le (R:=R) n
  have lo := gap_le (R:=R) n
  exact ⟨j,j8,y,k,by grind,l⟩

theorem kept (hx : Limit.Inner n x) (vu : norm2 v=1)
    (le : (G (n+1)).r ≤ (G n).r)
    (guarded : ∀ z ∈ (G n).pts,¬ Watch G n (gap R n ^ 2) z v f x) :
    ∀ j<8,row G f n (window x v j) → row G f (n+1) (window x v j) := by
  rintro j j8 ⟨z,m,u,h⟩
  obtain ⟨y,k,b⟩ := (G (n+1)).reach _ (next_inside hx vu j8)
  have no : ¬Compare (gap R n^2) (G n).r (G (n+1)) z v j f x :=
    fun p => guarded _ m (.inr ⟨j,j8,.inr p⟩)
  have rp := (G (n+1)).pos
  have l := b.enlarge (show 4*(G (n+1)).r ≤ 8*(G (n+1)).r by grind)
  have c := close _ no _ k ((h.join b.reverse).enlarge (by grind)) l
  refine ⟨y,k,?_,l⟩
  rw [cut_step]
  grind

theorem sound (views : Directions D V) (le : (G (n+1)).r ≤ (G n).r)
    (M : Model D δ e X L) (m : f∈L) (bad : Limit.Error V n (row G f n) (row G f (n+1)) x) :
    Alarm G V n (gap R n ^ 2) f x := by
  obtain ⟨hx,i,k,h⟩ := bad
  obtain ⟨d,u⟩ := views i
  apply Classical.byContradiction
  intro miss
  have guarded (z) (m : z∈(G n).pts) : ¬Watch G n (gap R n ^ 2) z (V i) f x :=
    fun w => miss ⟨i,by omega,z,m,w⟩
  have hits (z) (g : z∈(G n).pts) :=
    M.2.2.1 f m z (V i) ((G n).realm z g) d u
  exact h ⟨independent guarded,covered hx u hits guarded,kept hx u le guarded⟩

def epsilon (R : Type) [Field R] (n : Nat) :=
  mass R n * (gap R n)^2 * (area R n)⁻¹

theorem area_pos (n : Nat) : 0 < area R n := by
  have := Erdos188.OrderFacts.rule_natCast_nonneg (R:=R) (a:=n)
  have g := Erdos188.OrderFacts.rule_mul_pos (show 0<(n:R)+1 by grind)
    (Erdos188.OrderFacts.rule_sq_pos (show (n:R)+22≠0 by grind))
  unfold area
  grind

theorem epsilon_pos (n : Nat) : 0 < epsilon R n := by
  have u := positive (show (0:R)<1 by grind) n
  have y := positive (show (0:R)<1 by grind) (n+1)
  have g := gap_pos (R:=R) n
  exact Erdos188.OrderFacts.rule_mul_pos (Erdos188.OrderFacts.rule_mul_pos (Erdos188.OrderFacts.rule_mul_pos y u)
    (Erdos188.OrderFacts.rule_sq_pos (show gap R n≠0 by grind)))
    (Erdos188.OrderFacts.rule_inv_pos_iff.mpr (area_pos n))

theorem correct (n : Nat) : area R n * (epsilon R n * (gap R n ^ 2)⁻¹) = mass R n := by
  have a := area_pos (R:=R) n
  have g := gap_pos (R:=R) n
  have := Erdos188.OrderFacts.rule_sq_pos (show gap R n≠0 by grind)
  unfold epsilon
  grind

def Faults (G : ∀ n,Grid D n) (V : Nat → Pt R) (n : Nat) : Event R :=
  fun f => Limit.Error V n (row G f n) (row G f (n+1))

theorem stage (cl : AddClosed D) (views : Directions D V)
    (le : (G (n+1)).r ≤ (G n).r) (slack : 16*(G n).r ≤ δ (epsilon R n)) :
    Bill D δ (epsilon R n) (Faults G V n) (mass R n) := by
  have g := gap_pos (R:=R) n
  have h := alarm_bound cl views (epsilon_pos n)
    (Erdos188.OrderFacts.rule_sq_pos (show gap R n ≠ 0 by grind)) le slack
  rw [correct] at h
  exact h.weaken (fun M _ m _ b => sound views le M m b) (Std.le_refl _)

theorem grid_sequence (complete : Complete R) (dn : DensePlane D)
    (p : ∀e:R,0<e → 0<δ e) :
    ∃ G : ∀ n,Grid D n, ∀ n,(G (n+1)).r ≤ (G n).r ∧ 16*(G n).r ≤ δ (epsilon R n) := by
  let Y (n : Nat) := {g : Grid D n // 16*g.r ≤ δ (epsilon R n)}
  have get (n : Nat) (u : R) (up : 0<u) (us : u≤1) : ∃ g : Y n, g.val.r ≤ u := by
    have a := p (epsilon R n) (epsilon_pos n)
    obtain ⟨w,b,c,d⟩ := cutoff up (show 0<δ (epsilon R n)/16 by grind)
    obtain ⟨g,gr⟩ := grid complete dn n b (Std.le_trans c us)
    exact ⟨⟨g,by grind⟩,by dsimp;grind⟩
  let seed : Y 0 := Classical.choose (get 0 1 (by grind) (Std.le_refl _))
  let next (n : Nat) (z : Y n) := Classical.choose
    (get (n+1) z.val.r z.val.pos z.val.small)
  let seq (n : Nat) : Y n := Nat.rec (motive:=Y) seed next n
  refine ⟨fun n => (seq n).val,fun n => ⟨?_,(seq n).property⟩⟩
  exact Classical.choose_spec (get (n+1) (seq n).val.r (seq n).val.pos (seq n).val.small)

theorem no_model (complete : Complete R) (dn : DensePlane D) (cl : AddClosed D)
    (views : Directions D V) (full : Limit.Dense V) (model : Approximation D) : False := by
  obtain ⟨δ,p,h⟩ := model
  obtain ⟨G,charges⟩ := grid_sequence complete dn p
  have bills (n : Nat) : ∃ e,0<e ∧ Bill D δ e (Faults G V n) (mass R n) :=
    ⟨_,epsilon_pos _,stage cl views (charges n).1 (charges n).2⟩
  apply Limit.impossible complete full (table G)
  intro N
  obtain ⟨f,g⟩ := Invoice.select h bills N
  obtain ⟨b,eq⟩ := encode G f
  refine ⟨b,?_⟩
  rw [eq]
  exact g

end Sweep
end Erdos188.Repair.Sample

namespace Erdos188.Repair.Sample
open Mixed Mixed.Coordinates Packs

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
open Smooth

/-- Any finitely additive bounded-function mean suffices; only its two
specific off-diagonal limits, at distances 0 and 1, are required. -/
theorem no_law {F : R → Prop} {G : Type} {M : Mean G R}
    {X : G → Pt R → R} {c : R} (complete : Complete R) (field : Radius.Base F)
    (h : Law (Radius.D F) M X c) : False := by
  obtain ⟨V,views,dense⟩ := base_directions field complete
  exact Sweep.no_model complete (base_dense field complete) (additive_base field)
    (V:=V) views dense (base_approximation field complete h)

end Erdos188.Repair.Sample
