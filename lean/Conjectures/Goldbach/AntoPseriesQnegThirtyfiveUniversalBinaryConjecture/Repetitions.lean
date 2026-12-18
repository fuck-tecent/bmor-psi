import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.WeightBound
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Boxes

/-! A square of a large prime is rare among elements, with no modulus
multiplicity. Counting ideals in dyadic shells costs no logarithmic loss. -/
open Finset Filter Topology CMGold
open scoped Classical
noncomputable section
namespace Disc35
open UniqueFactorizationMonoid

def Repeated (X : ℕ) (a : R) := Rough X (prin a) ∧ ¬Squarefree (prin a)

theorem repeat_factor {X : ℕ} {a : R} (h : Repeated X a) :
    ∃ p : Idl, Prime p ∧ 3 < coord X p ∧ p*p ∣ prin a := by
  obtain ⟨hr,hs⟩ := h
  rw [squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hr.1] at hs
  push Not at hs
  obtain ⟨p,hp,hd⟩ := hs
  have hp' := irreducible_iff_prime.mp hp
  exact ⟨p,hp',hr.2 p hp' ((dvd_mul_right ..).trans hd),hd⟩

theorem fiber_two (s : Finset R) (I : Idl) :
    (s.filter (fun a => prin a = I)).card ≤ 2 := by
  by_cases h : (s.filter (fun a => prin a = I)).Nonempty
  · obtain ⟨a,ha⟩ := h
    apply le_trans _ (card_le_two (a:=a) (b:=-a))
    apply card_le_card
    intro b hb
    rw [mem_insert,mem_singleton]
    exact pair_sign ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

def LinearBall (A : ℝ) := 1 ≤ A ∧ ∀ n : ℕ, ((idealBall K n).card : ℝ) ≤ A*n

theorem LinearBall.real {A : ℝ} (ha : LinearBall A) (Y : ℝ) (hy : 0 ≤ Y) :
    ((idealBall K ⌊Y⌋₊).card : ℝ) ≤ A*Y :=
  (ha.2 _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hy) (zero_le_one.trans ha.1))

theorem multiples_bound {A Y : ℝ} (ha : LinearBall A) (hy : 0 ≤ Y)
    (s : Finset R) {d : Idl} (hd : d ≠ 0)
    (hs : ∀ a ∈ s, prin a ≠ 0 ∧ massN (prin a) ≤ Y ∧ d ∣ prin a) :
    (s.card:ℝ) ≤ 2*A*Y/massN d := by
  let t := idealBall K ⌊Y / massN d⌋₊
  have ht (a) (h : a ∈ s) : prin a ∈ t.image (fun J => d*J) := by
    obtain ⟨hn,hu,J,he⟩ := hs a h
    refine mem_image.mpr ⟨J,mem_idealBall.mpr ⟨?_,?_⟩,he.symm⟩
    · exact fun e => hn (by rw [he,e,mul_zero])
    rw [he,massN_mul,mul_comm] at hu
    exact Nat.le_floor ((le_div_iff₀ (massN_pos hd)).mpr hu)
  have h := (card_le_mul_card_image_of_maps_to ht 2 (fun b _ => fiber_two s b)).trans
    (Nat.mul_le_mul_left _ card_image_le)
  calc
    _ ≤ 2*(t.card:ℝ) := by exact_mod_cast h
    _ ≤ 2*(A*(Y/massN d)) := by
      gcongr
      exact ha.real _ (div_nonneg hy (massN_pos hd).le)
    _ = _ := by ring

theorem inverse_square_tail {A T : ℝ} (ha : LinearBall A) (ht : 0 < T) (s : Finset Idl)
    (hl : ∀ p ∈ s, T < massN p) :
    ∑ p ∈ s, 1 / massN p ^ 2 ≤ 4*A/T := by
  have ha' := zero_le_one.trans ha.1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((↑(s.sup fun p => p.absNorm):ℝ)/T) (by norm_num : (1:ℝ) < 2)
  have hu (p) (hp : p ∈ s) : massN p ≤ 2^n*T :=
    (Nat.cast_le.mpr (le_sup (f:=fun p : Idl => p.absNorm) hp)).trans ((div_lt_iff₀ ht).mp hn).le
  clear hn
  induction n generalizing T s with
  | zero =>
    have he : s = ∅ := eq_empty_of_forall_notMem (fun p hp =>
      (hl p hp).not_ge (by simpa using hu p hp))
    rw [he,sum_empty]; positivity
  | succ n ih =>
    let P := fun p : Idl => massN p ≤ 2*T
    have hc : s.filter P ⊆ idealBall K ⌊2*T⌋₊ := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact mem_idealBall.mpr ⟨nonzero_of_norm (Nat.cast_pos.mp (ht.trans (hl p h))),Nat.le_floor h'⟩
    have hc' := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hc)).trans (ha.real _ (by positivity))
    rw [← sum_filter_add_sum_filter_not s P]
    have hsmall : ∑ p ∈ s with P p, 1 / massN p ^ 2 ≤ A*(2*T)*(1/T^2) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℝ) ≤ 1/T^2))
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_le_sum fun p hp => ?_
      exact one_div_le_one_div_of_le (by positivity) (by
        have h := hl p (mem_filter.mp hp).1; gcongr)
    have hbig := ih (show 0 < 2*T by positivity) (s.filter fun p => ¬P p)
      (fun p hp => not_le.mp (mem_filter.mp hp).2)
      (fun p hp => by simpa only [pow_succ,mul_assoc] using hu p (mem_filter.mp hp).1)
    exact (add_le_add hsmall hbig).trans_eq (by field_simp; ring)

/-- Uniform in the set of elements. In particular one can impose any
fixed residue and use either summand in a shifted sum. -/
theorem repeat_negligible :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 < X → ∀ s : Finset R,
      (∀ a ∈ s, massN (prin a) ≤ 4*X) →
      ((s.filter (Repeated X)).card:ℝ) ≤ C*(X:ℝ)^(61/64:ℝ) := by
  obtain ⟨A,h₁,h₂⟩ := NP.card_idealBall_le K
  have ha : LinearBall A := ⟨h₁,h₂⟩
  have ha' := zero_lt_one.trans_le h₁
  refine ⟨32*A^2,by positivity,fun X hx s hs => ?_⟩
  let T := (X:ℝ)^(3/64:ℝ)
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have ht : 0 < T := by unfold T; positivity
  let u := (idealBall K ⌊4*(X:ℝ)⌋₊).filter (fun p => T < massN p)
  let t (p : Idl) := s.filter (fun a => prin a ≠ 0 ∧ p*p ∣ prin a)
  have he : s.filter (Repeated X) ⊆ u.biUnion t := by
    intro a h
    obtain ⟨h',hr⟩ := mem_filter.mp h
    obtain ⟨p,hp,hl,hd⟩ := repeat_factor hr
    have hu := norm_le_of_dvd ((dvd_mul_right ..).trans hd) hr.1.1
    rw [coord_gt_iff hx hp.ne_zero,cutoff_eq X hx] at hl
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_idealBall.mpr ⟨hp.ne_zero,
      hu.trans (Nat.le_floor (hs a h'))⟩,hl⟩,mem_filter.mpr ⟨h',hr.1.1,hd⟩⟩
  calc
    _ ≤ (↑(∑ p ∈ u, (t p).card):ℝ) := Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)
    _ ≤ ∑ p ∈ u, 2*A*(4*(X:ℝ)) * (1/massN p^2) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p hp => ?_
      have hn := (mem_idealBall.mp (mem_filter.mp hp).1).1
      rw [← mul_div_assoc,mul_one,sq,← massN_mul]
      apply multiples_bound ha (by positivity) _ (mul_ne_zero hn hn)
      intro a h
      obtain ⟨ha',hn',hd'⟩ := mem_filter.mp h
      exact ⟨hn',hs a ha',hd'⟩
    _ ≤ 2*A*(4*(X:ℝ)) * (4*A/T) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_square_tail ha ht u
        (fun p hp => (mem_filter.mp hp).2)) (by positivity)
    _ = _ := by
      rw [show (61/64:ℝ) = 1-3/64 by norm_num,Real.rpow_sub hx',Real.rpow_one]
      unfold T; ring

theorem repeat_shifted :
    ∃ C : ℝ, 0 < C ∧ ∀ z : R, ∀ᶠ X : ℕ in atTop,
      (((annulus X).filter (fun a => Repeated X a ∨ Repeated X (z-a))).card:ℝ)
        ≤ C*(X:ℝ)^(61/64:ℝ) := by
  obtain ⟨C,hc,h⟩ := repeat_negligible
  refine ⟨C+C,by positivity,fun z => ?_⟩
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (massN (prin z)))]
    with X hx hz
  let f := fun a : R => z-a
  have hin : Function.Injective f := fun _ _ he => sub_right_injective he
  have he : (annulus X).filter (fun a => Repeated X a ∨ Repeated X (z-a)) ⊆
      (annulus X).filter (Repeated X) ∪ (annulus X).filter (fun a => Repeated X (z-a)) := by
    intro a ha
    obtain ⟨hu,hl⟩ := mem_filter.mp ha
    exact mem_union.mpr (hl.imp (fun h => mem_filter.mpr ⟨hu,h⟩)
      (fun h => mem_filter.mpr ⟨hu,h⟩))
  apply (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans (card_union_le ..))).trans
  rw [Nat.cast_add,add_mul]
  apply add_le_add (h X hx _ (fun a ha => by linarith [(mem_annulus.mp ha).2, Nat.cast_nonneg (α:=ℝ) X]))
  have hh : (((annulus X).filter (fun a => Repeated X (z-a))).image f) ⊆
      ((annulus X).image f).filter (Repeated X) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem f (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  rw [← card_image_of_injective _ hin]
  apply (Nat.cast_le.mpr (card_le_card hh)).trans
  refine h X hx _ ?_
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  unfold f
  linarith [(mem_annulus.mp hb).2,massN_sub b z]


/-! A common finite product for both transfers. The list representation
supports induction by a distinguished coordinate. The equivalent finite
function representation connects directly to the box discrepancy theorem. -/
open Grid MaynardClassOrbit

def rows {α β : Type*} [DecidableEq β] (f : α → Finset β) : List α → Finset (List β)
  | [] => {[]}
  | a::l => (f a ×ˢ rows f l).image (fun x => x.1::x.2)

section Rows
variable {α β : Type*} [DecidableEq β] {f : α → Finset β} {a : α} {l : List α}

@[simp] theorem mem_rows_cons {b : β} {m : List β} :
    b::m ∈ rows f (a::l) ↔ b ∈ f a ∧ m ∈ rows f l := by
  simp [rows]

@[simp] theorem nil_notMem_rows : [] ∉ rows f (a::l) := by simp [rows]

theorem rows_length {m : List β} (h : m ∈ rows f l) : m.length = l.length := by
  induction l generalizing m with
  | nil => simpa [rows] using h
  | cons a l ih =>
    cases m with
    | nil => exact False.elim (nil_notMem_rows h)
    | cons b m => simp [ih (mem_rows_cons.mp h).2]

theorem sum_rows_cons {M : Type*} [AddCommMonoid M] (g : List β → M) :
    ∑ x ∈ rows f (a::l), g x = ∑ p ∈ f a, ∑ y ∈ rows f l, g (p::y) := by
  rw [rows,sum_image,sum_product]
  rintro ⟨p,u⟩ _ ⟨q,v⟩ _ he
  exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

theorem mem_rows_fn {n : ℕ} {u : Fin n → α} {v : Fin n → β} :
    List.ofFn v ∈ rows f (List.ofFn u) ↔ ∀ i, v i ∈ f (u i) := by
  induction n with
  | zero => simp [rows]
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ,mem_rows_cons,ih,Fin.forall_fin_succ]

theorem rows_pi (f : α → Finset β) (l : List α) :
    rows f l = (Fintype.piFinset (fun i : Fin l.length => f (l.get i))).image List.ofFn := by
  ext m
  rw [mem_image]
  constructor
  · intro h
    obtain ⟨v,hv⟩ : ∃ v : Fin l.length → β, List.ofFn v = m :=
      ⟨_,((List.ofFn_congr (rows_length h) m.get).symm.trans (List.ofFn_get _))⟩
    exact ⟨v,Fintype.mem_piFinset.mpr (mem_rows_fn.mp (by rwa [hv,List.ofFn_get])),hv⟩
  rintro ⟨v,h,rfl⟩
  simpa only [List.ofFn_get] using (mem_rows_fn (u:=l.get) (v:=v) (f:=f)).mpr (Fintype.mem_piFinset.mp h)

end Rows

def gridCut (X i : ℕ) : ℕ := ⌊Real.exp ((i:ℝ)*logScale X)⌋₊

def slot (X j : ℕ) := band (digitClass j)
  (gridCut X (left (forget j))) (gridCut X (right (forget j)))

def packet (X : ℕ) (a : List ℕ) := rows (slot X) a

def ValidDigits (a : List ℕ) := ∀ j ∈ a, 0 < j ∧ forget j < 14

theorem packet_box (X : ℕ) (a : List ℕ) :
    packet X a = (box (fun i => digitClass (a.get i))
      (fun i => gridCut X (left (forget (a.get i))))
      (fun i => gridCut X (right (forget (a.get i))))).image List.ofFn :=
  rows_pi (slot X) a

theorem mem_band {C : Cl} {l u : ℕ} {p : Idl} :
    p ∈ band C l u ↔ Prime p ∧ cl p = C ∧ l < p.absNorm ∧ p.absNorm ≤ u := by
  have ht (n : ℕ) : p ∈ thetaSet n (fun I => idealClass I = C) ↔
      Prime p ∧ cl p = C ∧ p.absNorm ≤ n := by
    simp only [thetaSet,mem_filter,mem_idealBall]
    by_cases hp : Prime p
    · rw [idealClass_eq hp.ne_zero,cl_eq hp.ne_zero]
      have := hp.ne_zero
      tauto
    tauto
  rw [band,Finset.mem_sdiff,ht,ht,← not_le]
  tauto

theorem mem_slot {X j : ℕ} (hx : 1 < X) {p : Idl} :
    p ∈ slot X j ↔ Prime p ∧ cl p = digitClass j ∧ InBin (forget j) (coord X p) := by
  rw [slot,mem_band]
  refine and_congr_right fun hp => and_congr_right fun _ => ?_
  rw [InBin,coord_gt_iff hx hp.ne_zero,coord_le_iff hx hp.ne_zero,
    gridCut,gridCut,Nat.floor_lt (Real.exp_pos _).le,Nat.le_floor_iff (Real.exp_pos _).le]
  rfl

theorem mem_slot_label {X j : ℕ} (hx : 1 < X) (hj : 0 < j) (hi : forget j < 14) {p : Idl} :
    p ∈ slot X j ↔ Prime p ∧ label X p = j := by
  rw [mem_slot hx,label_eq_iff hj hi]
  exact and_congr_right fun _ => and_comm

theorem mem_packet {X : ℕ} (hx : 1 < X) {a : List ℕ} (hv : ValidDigits a) {l : List Idl} :
    l ∈ packet X a ↔ (∀ p ∈ l, Prime p) ∧ l.map (label X) = a := by
  unfold packet
  induction a generalizing l with
  | nil => cases l <;> simp [rows]
  | cons j a ih =>
    obtain ⟨hj,hi⟩ := hv j List.mem_cons_self
    cases l with
    | nil => simp
    | cons p l =>
      rw [mem_rows_cons,mem_slot_label hx hj hi,ih (fun k hk => hv k (List.mem_cons_of_mem _ hk)),
        List.forall_mem_cons,List.map_cons,List.cons.injEq]
      tauto

theorem packet_primes {X : ℕ} {l : List Idl} {a : List ℕ} (h : l ∈ packet X a) :
    ∀ p ∈ l, Prime p := by
  unfold packet at h
  induction a generalizing l with
  | nil => simp [rows] at h; simp [h]
  | cons j a ih =>
    cases l with
    | nil => exact False.elim (nil_notMem_rows h)
    | cons p l =>
      obtain ⟨hp,hl⟩ := mem_rows_cons.mp h
      exact List.forall_mem_cons.mpr ⟨(mem_band.mp hp).1,ih hl⟩

theorem factors_of_list {l : List Idl} (h : ∀ p ∈ l, Prime p) :
    normalizedFactors l.prod = (l : Multiset Idl) :=
  normalizedFactors_prod_of_prime (m:=(l : Multiset Idl)) h

theorem packet_factors {X : ℕ} {l : List Idl} {a : List ℕ} (h : l ∈ packet X a) :
    normalizedFactors l.prod = (l : Multiset Idl) := factors_of_list (packet_primes h)

theorem packet_rough {X : ℕ} (hx : 1 < X) {l : List Idl} {a : List ℕ} (h : l ∈ packet X a) :
    Rough X l.prod := by
  have hn := List.prod_ne_zero (l:=l) (fun e => (packet_primes h 0 e).ne_zero rfl)
  rw [rough_iff hn,packet_factors h]
  unfold packet at h
  induction a generalizing l with
  | nil => simp [rows] at h; simp [h]
  | cons j a ih =>
    cases l with
    | nil => exact False.elim (nil_notMem_rows h)
    | cons p l =>
      obtain ⟨hp,hl⟩ := mem_rows_cons.mp h
      have he := (mem_slot hx).mp hp
      have ht : (3:ℝ) ≤ left (forget j) := by exact_mod_cast (bin_bounds _).1
      have hn' := List.prod_ne_zero (l:=l) (fun e => (packet_primes hl 0 e).ne_zero rfl)
      exact List.forall_mem_cons.mpr ⟨ht.trans_lt he.2.2.1,ih hl hn'⟩

theorem cl_list {l : List Idl} (h : ∀ p ∈ l, Prime p) : cl l.prod = (l.map cl).prod := by
  induction l with
  | nil => simpa using cl_span 1
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.prod_cons,cl_mul h.1.ne_zero (List.prod_ne_zero (fun e => (h.2 0 e).ne_zero rfl)),
      ih h.2,List.map_cons,List.prod_cons]

theorem packet_class {X : ℕ} (hx : 1 < X) {a : List ℕ} (hv : ValidDigits a) {l : List Idl}
    (h : l ∈ packet X a) : cl l.prod = (a.map digitClass).prod := by
  obtain ⟨hp,rfl⟩ := (mem_packet hx hv).mp h
  rw [cl_list hp,List.map_map]
  simp [Function.comp_def]

end Disc35
end
