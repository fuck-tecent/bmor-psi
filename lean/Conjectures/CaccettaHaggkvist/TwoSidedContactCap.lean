import Mathlib
private theorem RingStep.segment : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → Set.InjOn f (Set.Iio (k+1)) ∧ ∀ i < k+1, ∀ j < k+1, i ≠ j → Walk A (k+1-((j+k+1-i)%(k+1))) (f j) (f i))) := by
  classical
  intro k V _ _ Rel Walk Avoid Word hk A f avoid word
  obtain ⟨close,step⟩ := word
  have distinct (i j : ℕ) (lt : i < j) (hj : j < k+1) : f i ≠ f j := by
    intro e
    apply avoid (f i) (j-i) (by omega) (by omega)
    refine ⟨fun t => f (i+t),rfl,?_,fun t ht => step (i+t) (by omega)⟩
    exact (congrArg f (show i+(j-i) = j by omega)).trans e.symm
  constructor
  · intro i hi j hj e
    exact le_antisymm (le_of_not_gt (fun h => distinct j i h hi e.symm))
      (le_of_not_gt (fun h => distinct i j h hj e))
  · intro i hi j hj ne
    let n := k+1
    have hi' : i < n := hi
    have hj' : j < n := hj
    have endpos : (j + (n - ((j+n-i) % n))) % n = i := by
      rcases lt_or_gt_of_ne ne with h|h
      · rw [show j+n-i = j-i+n by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (show j-i < n by omega),show j+(n-(j-i)) = i+n by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt hi']
      · rw [Nat.mod_eq_of_lt (show j+n-i < n by omega),show j+(n-(j+n-i)) = i by omega,
          Nat.mod_eq_of_lt hi']
    have wrap (a) (ha : a < n) : A (f a) (f ((a+1) % n)) := by
      have next := step a (by omega)
      by_cases h : a+1 < n
      · rw [Nat.mod_eq_of_lt h]
        exact next
      · have last : a+1 = n := by omega
        rw [last,Nat.mod_self,← close]
        rwa [last] at next
    change Walk A (n - ((j+n-i) % n)) (f j) (f i)
    refine ⟨fun t => f ((j+t) % n),congrArg f (Nat.mod_eq_of_lt hj'),congrArg f endpos,?_⟩
    intro t _
    have h := wrap _ (Nat.mod_lt (j+t) (show 0 < n by omega))
    rw [Nat.mod_add_mod,Nat.add_assoc] at h
    exact h

private theorem CHCap.window : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    (2 ≤ k → ∀ A f, Avoid A → Word A f → ∀ i < k+1, ∀ j < k+1, ∀ w, A (f i) w → A w (f j) → (j+k+1-i)%(k+1) = 1 ∨ (j+k+1-i)%(k+1) = 2)) := by
  classical
  intro k V _ _ Rel Walk Avoid Word hk A f avoid word
  obtain ⟨_,back⟩ := RingStep.segment k V hk A f avoid word
  have bound (i j : ℕ) (hi : i < k+1) (hj : j < k+1) (ne : i ≠ j)
      (d : ℕ) (hd : 0 < d) (path : Walk A d (f i) (f j)) :
      (i < j → j - i ≤ d) ∧ (j < i → j + k + 1 - i ≤ d) := by
    let m := k+1-((j+k+1-i)%(k+1))
    have h : Walk A m (f j) (f i) := back i hi j hj ne
    obtain ⟨g,g0,gm,gs⟩ := h
    obtain ⟨p,p0,pd,ps⟩ := path
    have big : k < d+m := by
      by_contra! small
      apply avoid (f i) (d+m) (by omega) small
      refine ⟨fun t => if t < d then p t else g (t-d),by simpa [hd] using p0,
        by simp [gm],?_⟩
      intro t ht
      dsimp only
      by_cases lt : t < d
      · rw [ite_eq_left lt]
        by_cases e : t+1 < d
        · rw [ite_eq_left e]
          exact ps t lt
        · rw [ite_eq_right e,show t+1=d by omega,Nat.sub_self,g0,← pd]
          simpa only [show t+1=d by omega] using ps t lt
      · rw [ite_eq_right lt,ite_eq_right (show ¬ t+1 < d by omega),show t+1-d = t-d+1 by omega]
        exact gs (t-d) (by omega)
    dsimp only [m] at big
    constructor
    · intro lt
      rw [show j+k+1-i = j-i+(k+1) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (show j-i < k+1 by omega)] at big
      omega
    · intro lt
      rw [Nat.mod_eq_of_lt (show j+k+1-i < k+1 by omega)] at big
      omega
  intro i hi j hj w e g
  have path : Walk A 2 (f i) (f j) := by
    refine ⟨fun t => if t = 0 then f i else if t = 1 then w else f j,by simp,by simp,?_⟩
    intro t ht
    rcases show t=0 ∨ t=1 by omega with rfl|rfl
    · exact e
    · exact g
  have ne : i ≠ j := by
    rintro rfl
    exact avoid _ 2 (by omega) hk path
  have B := bound i j hi hj ne 2 (by omega) path
  rcases lt_or_gt_of_ne ne with h|h
  · rw [show j+k+1-i = j-i+(k+1) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show j-i < k+1 by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show j+k+1-i < k+1 by omega)]
    omega

theorem Conjectures.CaccettaHaggkvist.TwoSidedContactCap : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Word : Rel → (ℕ → V) → Prop := fun A f => f (k+1) = f 0 ∧ ∀ i ≤ k, A (f i) (f (i+1))
    let SetOf : (ℕ → V) → Finset V := fun f => (Finset.range (k+1)).image f
    let Mouth : Rel → Finset V → V → ℕ := fun A S w => (S ∩ Out (Rev A) w).card
    (2 ≤ k → ∀ A f, Avoid A → Word A f → ∀ w, 0 < Mouth A (SetOf f) w → 0 < Mouth (Rev A) (SetOf f) w → Mouth A (SetOf f) w + Mouth (Rev A) (SetOf f) w ≤ 3)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Word SetOf Mouth hk A f avoid word w u v
  let X := SetOf f ∩ Out (Rev A) w
  let Y := SetOf f ∩ Out A w
  change 0 < X.card at u
  change 0 < Y.card at v
  change X.card + Y.card ≤ 3
  have indices (z) (hz : z ∈ SetOf f) : ∃ i, i < k+1 ∧ f i = z := by
    simpa only [SetOf,Finset.mem_image,Finset.mem_range] using hz
  let ι := fun z => if h : z ∈ SetOf f then (indices z h).choose else 0
  have idx (z) (h : z ∈ SetOf f) : ι z < k+1 ∧ f (ι z) = z := by
    simp only [ι,dite_eq_left h]
    exact (indices z h).choose_spec
  let d := fun x y => (ι y+k+1-ι x)%(k+1)
  have window (x) (hx : x ∈ X) (y) (hy : y ∈ Y) :
      (d x y = 1 ∨ d x y = 2) ∧ (ι y = ι x + d x y ∨ ι y + k + 1 = ι x + d x y) := by
    obtain ⟨xi,xe⟩ := Finset.mem_inter.mp hx
    obtain ⟨yi,ye⟩ := Finset.mem_inter.mp hy
    obtain ⟨il,ix⟩ := idx x xi
    obtain ⟨jl,jy⟩ := idx y yi
    refine ⟨CHCap.window k V hk A f avoid word _ il _ jl w ?_ ?_,?_⟩
    · rw [ix]
      exact (Finset.mem_filter.mp xe).2
    · rw [jy]
      exact (Finset.mem_filter.mp ye).2
    · dsimp only [d]
      by_cases lt : ι y < ι x
      · rw [Nat.mod_eq_of_lt (show ι y + k + 1 - ι x < k+1 by omega)]
        omega
      · rw [show ι y+k+1-ι x = ι y-ι x+(k+1) by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (show ι y-ι x < k+1 by omega)]
        omega
  have row (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) (ne : y ≠ z) :
      d x y ≠ d x z := by
    have a := (window x hx y hy).2
    have b := (window x hx z hz).2
    obtain ⟨yl,ey⟩ := idx y (Finset.mem_inter.mp hy).1
    obtain ⟨zl,ez⟩ := idx z (Finset.mem_inter.mp hz).1
    intro eq
    exact ne (ey.symm.trans ((congrArg f (show ι y = ι z by omega)).trans ez))
  have col (y) (hy : y ∈ Y) (x) (hx : x ∈ X) (z) (hz : z ∈ X) (ne : x ≠ z) :
      d x y ≠ d z y := by
    have a := (window x hx y hy).2
    have b := (window z hz y hy).2
    obtain ⟨xl,ex⟩ := idx x (Finset.mem_inter.mp hx).1
    obtain ⟨zl,ez⟩ := idx z (Finset.mem_inter.mp hz).1
    intro eq
    exact ne (ex.symm.trans ((congrArg f (show ι x = ι z by omega)).trans ez))
  have x2 : X.card ≤ 2 := by
    by_contra! large
    obtain ⟨y,hy⟩ := Finset.card_pos.mp v
    obtain ⟨x,hx,z,hz,t,ht,p,q,r⟩ := Finset.two_lt_card.mp large
    have a := (window x hx y hy).1
    have b := (window z hz y hy).1
    have c := (window t ht y hy).1
    have ab := col y hy x hx z hz p
    have ac := col y hy x hx t ht q
    have bc := col y hy z hz t ht r
    omega
  have y2 : Y.card ≤ 2 := by
    by_contra! large
    obtain ⟨x,hx⟩ := Finset.card_pos.mp u
    obtain ⟨y,hy,z,hz,t,ht,p,q,r⟩ := Finset.two_lt_card.mp large
    have a := (window x hx y hy).1
    have b := (window x hx z hz).1
    have c := (window x hx t ht).1
    have ab := row x hx y hy z hz p
    have ac := row x hx y hy t ht q
    have bc := row x hx z hz t ht r
    omega
  by_contra! large
  obtain ⟨x,hx,z,hz,p⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
  obtain ⟨y,hy,t,ht,q⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  have ab := row x hx y hy t ht q
  have ac := col y hy x hx z hz p
  have cd := row z hz y hy t ht q
  obtain ⟨a,aa⟩ := window x hx y hy
  obtain ⟨b,bb⟩ := window x hx t ht
  obtain ⟨c,cc⟩ := window z hz y hy
  obtain ⟨e,ee⟩ := window z hz t ht
  have alt : d x y + d z t + 2 = d x t + d z y ∨
      d x t + d z y + 2 = d x y + d z t := by omega
  clear a b c e ab ac cd
  omega
