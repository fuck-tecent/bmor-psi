import Mathlib

-- Interval sums, autocorrelation, triangular sums and cell parameters.
noncomputable section
namespace TH
open Finset
open scoped Classical

abbrev Seq := ℕ → ℝ
def S (a : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 (min N t), a i * ∑ j ∈ Icc 1 (min N (t-i)), a j
def D (a : Seq) (N h x : ℕ) : ℝ :=
  ∑ j ∈ Ioc (x-h) (min x N), a j
def Energy (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
def Good (a : Seq) (N : ℕ) (B : ℝ) : Prop :=
  Energy a N B ∧ (∀ i ∈ Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Icc 1 N, a i) = 0

def P (a : Seq) (N : ℕ) : ℝ :=
  (range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
def C (a : Seq) (N k : ℕ) : ℝ := ∑ i ∈ Icc 1 (N-k), a i*a (i+k)
def mass (g : Seq) (Q : ℕ) : ℝ := ∑ x ∈ Icc 1 Q, g x
def norm1 (g : Seq) (Q : ℕ) : ℝ := ∑ x ∈ Icc 1 Q, |g x|
def rev (Q : ℕ) (g : Seq) (x : ℕ) : ℝ := g (Q+1-x)
def slide (o Q : ℕ) (g : Seq) (x : ℕ) : ℝ :=
  if o < x ∧ x ≤ o+Q then g (x-o) else 0
def grid {ι : Type} (s : Finset ι) (o : ι → ℕ) (Q : ℕ) (g : Seq) (x : ℕ) : ℝ :=
  ∑ i ∈ s, slide (o i) Q g x
def cell (m e : ℕ) : ℕ := 2^(2*e-4*m)
def capW (m e : ℕ) : ℕ := 2^(2*e-8*m)
def zones (m : ℕ) : ℕ := 2^(4*m)
def totalN (e : ℕ) : ℕ := 2^(2*e)
def Z (e : ℕ) : ℝ := 2^e

structure Seed (m e : ℕ) (g : Seq) : Prop where
  bal : mass g (cell m e) = 0
  small : ∀ x ∈ Icc 1 (cell m e), |g x| ≤ (2:ℝ)^(9*m) / Z e
  l1 : norm1 g (cell m e) ≤ 4 * m * Z e
  big : (m:ℝ) * (Z e)^2 / 8 ≤ S g (cell m e) (cell m e)
  en : ∀ h : ℕ, 1 ≤ h → ∀ T : Finset ℕ,
    (∑ x ∈ T, (D g (cell m e) h x)^2) ≤ 96 * (Z e)^2 * min (h:ℝ) (capW m e)

end TH
end

-- Base-five positions distinguish all sums of four tags without carries.
noncomputable section
namespace TH
open Finset
open scoped Classical

def tag (i : ℕ) := 5^i - 1

theorem tag_add (i : ℕ) : tag i + 1 = 5^i :=
  Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

theorem tag_strict : StrictMono tag := by
  intro a b h
  have he := Nat.pow_lt_pow_right (by decide : 1 < 5) h
  have := tag_add a
  have := tag_add b
  omega

theorem mod_power (i t : ℕ) :
    5^i % (5^t*5) ≤ 5^t ∧
    (i = t → 5^i % (5^t*5) = 5^t) ∧ (i ≠ t → 5*(5^i % (5^t*5)) ≤ 5^t) := by
  have hp : 0 < 5^t := by positivity
  by_cases h : i ≤ t
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 5) h
    rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨h',fun e => by rw [e],fun e => ?_⟩
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hd : 5^t*5 ∣ 5^i := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow 5 (by omega)
    rw [Nat.mod_eq_zero_of_dvd hd]
    omega

theorem mod_sum4 (t a b c d : ℕ) :
    (5^a+5^b+5^c+5^d) % (5^t*5) =
    5^a % (5^t*5) + 5^b % (5^t*5) + 5^c % (5^t*5) + 5^d % (5^t*5) := by
  have h₁ := (mod_power a t).1
  have h₂ := (mod_power b t).1
  have h₃ := (mod_power c t).1
  have h₄ := (mod_power d t).1
  have hp : 0 < 5^t := by positivity
  rw [Nat.add_mod, Nat.add_mod (5^a+5^b) (5^c), Nat.add_mod (5^a) (5^b)]
  rw [Nat.mod_eq_of_lt (show 5^a % (5^t*5) + 5^b % (5^t*5) < 5^t*5 by omega)]
  rw [Nat.mod_eq_of_lt (show 5^a % (5^t*5) + 5^b % (5^t*5) + 5^c % (5^t*5) < 5^t*5 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem tag_four {i a b c d e f g : ℕ}
    (he : tag i+tag a+tag b+tag c=tag d+tag e+tag f+tag g) :
    i = d ∨ i = e ∨ i = f ∨ i = g := by
  have h : 5^i+5^a+5^b+5^c=5^d+5^e+5^f+5^g := by
    simp only [← tag_add]
    omega
  have hv := congrArg (fun n => n % (5^i*5)) h
  rw [mod_sum4,mod_sum4] at hv
  by_contra! nn
  obtain ⟨hd,he',hf,hg⟩ := nn
  have h1 := (mod_power i i).2.1 rfl
  have h2 := (mod_power d i).2.2 (Ne.symm hd)
  have h3 := (mod_power e i).2.2 (Ne.symm he')
  have h4 := (mod_power f i).2.2 (Ne.symm hf)
  have h5 := (mod_power g i).2.2 (Ne.symm hg)
  have hp : 0 < 5^i := by positivity
  omega

theorem tag_pair {i j k l : ℕ} (h : tag i + tag j = tag k + tag l) :
    (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
  have hx : tag i+tag j+tag i+tag j=tag k+tag l+tag k+tag l := by omega
  have h' : i=k ∨ i=l := by
    rcases tag_four hx with h1|h1|h1|h1 <;> simp [h1]
  rcases h' with rfl|rfl
  · exact Or.inl ⟨rfl,tag_strict.injective (by omega)⟩
  · exact Or.inr ⟨rfl,tag_strict.injective (by omega)⟩

abbrev Idx := ℕ × ℕ
def pairs (m : ℕ) : Finset Idx := range m ×ˢ range m
def topTag (m : ℕ) : ℕ := tag (m-1)
def startR (m : ℕ) : ℕ := zones m - (3*topTag m+2)
def startL (m : ℕ) : ℕ := topTag m+1
def forward (m : ℕ) (b : Idx) : ℕ := startL m + tag b.1 + (topTag m - tag b.2)
def backward (m : ℕ) (b : Idx) : ℕ := startR m + tag b.1 + tag b.2

theorem tag_top {m i : ℕ} (hi : i < m) : tag i ≤ topTag m :=
  tag_strict.monotone (by omega)

theorem zones_room {m : ℕ} (hm : 6 ≤ m) : 4*topTag m + 4 ≤ zones m := by
  have ht : 5^(m-1) ≤ 2^(3*(m-1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hz : 4*5^(m-1) ≤ zones m := by
    apply (Nat.mul_le_mul_left _ ht).trans
    rw [zones, show 4 = 2^2 by rfl, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := tag_add (m-1)
  unfold topTag
  omega

theorem pair_card (m : ℕ) : (pairs m).card = m^2 := by simp [pairs,sq]

end TH
end

-- The multiplicity bound for a sum of four tags is uniform in the number of cells.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem pair_mem {m : ℕ} {b : Idx} : b ∈ pairs m ↔ b.1 < m ∧ b.2 < m := by
  simp [pairs]

theorem forward_eq {m : ℕ} {i j : Idx} (hi : i ∈ pairs m) (hj : j ∈ pairs m)
    (h : forward m i = forward m j) : j = i ∨ (i.1=i.2 ∧ j.1=j.2) := by
  unfold forward at h
  have hi' := tag_top (pair_mem.mp hi).2
  have hj' := tag_top (pair_mem.mp hj).2
  have he : tag i.1 + tag j.2 = tag j.1 + tag i.2 := by omega
  rcases tag_pair he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact Or.inl (Prod.ext h₁.symm h₂)
  · exact Or.inr ⟨h₁,h₂.symm⟩

def repeats (m : ℕ) (i : Idx) : ℕ := 1 + if i.1=i.2 then m else 0

theorem repeats_ok {m : ℕ} (i : Idx) (hi : i ∈ pairs m) :
    ((pairs m).filter fun j => forward m j = forward m i).card ≤ repeats m i := by
  let T := if i.1 = i.2 then (range m).image (fun k => (k,k)) else (∅ : Finset Idx)
  have ht : T.card ≤ if i.1=i.2 then m else 0 := by
    unfold T
    split
    · exact card_image_le.trans (card_range m).le
    · simp
  have hs : ((pairs m).filter fun j => forward m j = forward m i) ⊆ insert i T := by
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    rw [mem_insert]
    rcases forward_eq hi hb he.symm with he'|⟨h₁,h₂⟩
    · exact Or.inl he'
    right
    unfold T
    rw [ite_eq_left h₁]
    exact mem_image.mpr ⟨b.1,mem_range.mpr (pair_mem.mp hb).1, Prod.ext rfl h₂⟩
  unfold repeats
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by omega))

theorem repeats_sum (m : ℕ) : (∑ i ∈ pairs m, (repeats m i : ℝ)) = 2*(m:ℝ)^2 := by
  simp only [pairs,sum_product,repeats,Nat.cast_add,Nat.cast_one,apply_ite Nat.cast,Nat.cast_zero,
    sum_add_distrib]
  simp [sum_const,nsmul_eq_mul]
  have ht : (∑ x ∈ range m, if x < m then (m:ℝ) else 0) = ∑ _ ∈ range m, (m:ℝ) :=
    sum_congr rfl fun _ hx => ite_eq_left (mem_range.mp hx)
  rw [ht, sum_const, nsmul_eq_mul,card_range]
  ring

theorem back_repeats {m : ℕ} (i : Idx) (_hi : i ∈ pairs m) :
    ((pairs m).filter fun j => backward m j = backward m i).card ≤ 2 := by
  have hs : ((pairs m).filter fun j => backward m j = backward m i) ⊆ {i, (i.2,i.1)} := by
    intro b hb
    have he := (mem_filter.mp hb).2
    unfold backward at he
    rcases tag_pair (show tag b.1 + tag b.2 = tag i.1 + tag i.2 by omega) with
      ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact mem_insert.mpr (Or.inl (Prod.ext h₁ h₂))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext h₁ h₂)))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))

def hits (m t : ℕ) : Finset (Idx × Idx) :=
  (pairs m ×ˢ pairs m).filter fun p => backward m p.1 + backward m p.2 = t

theorem hits_bound (m t : ℕ) : (hits m t).card ≤ 256 := by
  rcases (hits m t).eq_empty_or_nonempty with h0|⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hz⟩
  · simp [h0]
  let F : Finset ℕ := {a,b,c,d}
  have hc : F.card ≤ 4 := by
    apply (card_insert_le _ _).trans
    have h₁ := card_insert_le b ({c,d} : Finset ℕ)
    have h₂ := card_insert_le c ({d} : Finset ℕ)
    rw [card_singleton] at h₂
    omega
  let U := F ×ˢ F
  have hsub : hits m t ⊆ U ×ˢ U := by
    rintro ⟨⟨i,j⟩,⟨k,l⟩⟩ hi
    have h₁ := (mem_filter.mp hz).2
    have h₂ := (mem_filter.mp hi).2
    simp only [backward] at h₁ h₂
    have hh {x y z w : ℕ}
        (he : tag x+tag y+tag z+tag w = tag a+tag b+tag c+tag d) : x ∈ F := by
      simpa only [F,mem_insert,mem_singleton] using tag_four he
    simp only [U,mem_product]
    exact ⟨⟨hh (y:=j) (z:=k) (w:=l) (by omega),hh (y:=i) (z:=k) (w:=l) (by omega)⟩,
      hh (y:=i) (z:=j) (w:=l) (by omega),hh (y:=i) (z:=j) (w:=k) (by omega)⟩
  apply (card_le_card hsub).trans
  simp only [U,card_product]
  exact Nat.mul_le_mul (Nat.mul_le_mul hc hc) (Nat.mul_le_mul hc hc)

def room (m : ℕ) (c : Idx → ℕ) : Prop :=
  ∀ i ∈ pairs m, topTag m+1 ≤ c i ∧ c i+topTag m+2 ≤ zones m

theorem zone_bounds {m : ℕ} (hm : 6 ≤ m) :
    room m (forward m) ∧ room m (backward m) := by
  have := zones_room hm
  constructor <;> intro i hi <;>
    have h₁ := tag_top (pair_mem.mp hi).1 <;>
    have h₂ := tag_top (pair_mem.mp hi).2 <;>
    simp only [forward,backward,startL,startR] <;> omega

end TH
end

-- Reversing an inner factor preserves every autocorrelation of the product.
noncomputable section
namespace TH
open Finset
open scoped Classical

private def overlap (u v N Q k : ℕ) : Finset ℕ :=
  (Icc 1 (N-k)).filter fun x => (u < x ∧ x ≤ u+Q) ∧ (v < x+k ∧ x+k ≤ v+Q)

private theorem restrict_pair (u v N Q k : ℕ) (g : Seq) :
    (∑ x ∈ Icc 1 (N-k), slide u Q g x * slide v Q g (x+k)) =
      ∑ x ∈ overlap u v N Q k, g (x-u) * g (x+k-v) := by
  rw [overlap, sum_filter]
  refine sum_congr rfl ?_
  intro x _
  by_cases h : u < x ∧ x ≤ u+Q
  · by_cases h' : v < x+k ∧ x+k ≤ v+Q <;> simp [slide,h,h']
  · simp [slide,h]

private theorem reflect_pair {u v N Q : ℕ} (hv : v + Q ≤ N)
    (g : Seq) (k : ℕ) :
    (∑ x ∈ Icc 1 (N-k), slide u Q g x * slide v Q g (x+k)) =
    (∑ x ∈ Icc 1 (N-k), slide u Q (rev Q g) x * slide v Q (rev Q g) (x+k)) := by
  rw [restrict_pair, restrict_pair]
  let F (x : ℕ) := u+v+Q+1-(x+k)
  have h : ∀ x ∈ overlap u v N Q k,
      F x ∈ overlap u v N Q k ∧ F (F x) = x ∧
      Q+1-(F x-u) = x+k-v ∧ Q+1-(F x+k-v) = x-u := by
    intro x hx
    simp only [overlap, mem_filter, mem_Icc, F] at hx ⊢
    omega
  refine sum_bij (fun x _ => F x) (fun x hx => (h x hx).1) ?_ ?_ ?_
  · intro x hx y hy he
    exact (h x hx).2.1.symm.trans ((congrArg F he).trans (h y hy).2.1)
  · intro x hx
    exact ⟨F x,(h x hx).1,(h x hx).2.1⟩
  · intro x hx
    obtain ⟨_,_,h₁,h₂⟩ := h x hx
    rw [rev, rev, h₁, h₂, mul_comm]

private theorem expand_grid {ι : Type} (s : Finset ι) (o : ι → ℕ)
    (N Q : ℕ) (g : Seq) (k : ℕ) :
    C (grid s o Q g) N k =
    ∑ i ∈ s, ∑ j ∈ s, ∑ x ∈ Icc 1 (N-k), slide (o i) Q g x * slide (o j) Q g (x+k) := by
  simp only [C, grid, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem grid_flip {ι : Type} {s : Finset ι} {o : ι → ℕ} {N Q : ℕ}
    (ho : ∀ i ∈ s, o i + Q ≤ N) (g : Seq) (k : ℕ) :
    C (grid s o Q g) N k = C (grid s o Q (rev Q g)) N k := by
  rw [expand_grid, expand_grid]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j hj =>
    reflect_pair (u := o i) (ho j hj) g k

theorem mass_rev (g : Seq) (Q : ℕ) : mass (rev Q g) Q = mass g Q := by
  unfold mass
  refine sum_bij (fun x _ => Q+1-x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rw [mem_Icc] at hx ⊢
    omega
  · intro x hx y hy he
    rw [mem_Icc] at hx hy
    omega
  · intro x hx
    rw [mem_Icc] at hx
    exact ⟨Q+1-x, mem_Icc.mpr (by omega), by omega⟩

theorem norm1_rev (g : Seq) (Q : ℕ) : norm1 (rev Q g) Q = norm1 g Q :=
  mass_rev (fun i => |g i|) Q

private theorem rev_window (g : Seq) (Q h x : ℕ) :
    D (rev Q g) Q h x = D g Q h (Q+h-x) := by
  unfold D
  refine sum_bij (fun j _ => Q+1-j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    rw [mem_Ioc] at hj ⊢
    omega
  · intro j hj l hl he
    rw [mem_Ioc] at hj hl
    omega
  · intro j hj
    rw [mem_Ioc] at hj
    exact ⟨Q+1-j, mem_Ioc.mpr (by omega), by omega⟩

theorem rev_energy {g : Seq} {Q h : ℕ} {L : ℝ}
    (hb : ∀ T : Finset ℕ, (∑ x ∈ T, (D g Q h x)^2) ≤ L) (T : Finset ℕ) :
    (∑ x ∈ T, (D (rev Q g) Q h x)^2) ≤ L := by
  let s := T.filter fun x => x ≤ Q+h
  have hs : s ⊆ T := filter_subset _ _
  have he : (∑ x ∈ s, (D (rev Q g) Q h x)^2) = ∑ x ∈ T, (D (rev Q g) Q h x)^2 := by
    apply sum_subset hs
    intro x hx hxs
    have ht : Q+h < x := lt_of_not_ge fun hle => hxs (mem_filter.mpr ⟨hx,hle⟩)
    have hem : Ioc (x-h) (min x Q) = ∅ := by
      ext j
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    simp [D,hem]
  rw [← he]
  let F (x : ℕ) := Q+h-x
  have hinj : Set.InjOn F (↑s : Set ℕ) := by
    intro x hx y hy heq
    have h₁ : x ≤ Q+h := (mem_filter.mp hx).2
    have h₂ : y ≤ Q+h := (mem_filter.mp hy).2
    unfold F at heq
    omega
  have hb' := hb (s.image F)
  rw [sum_image hinj] at hb'
  simpa only [rev_window, F] using hb'

end TH
end

-- Transfer the square budget of one cell to disjoint translates.
noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem shift_window {N Q o : ℕ} (ho : o+Q ≤ N) (g : Seq) (h x : ℕ) :
    D (slide o Q g) N h x = D g Q h (x-o) := by
  unfold D slide
  rw [← sum_filter]
  refine sum_bij (fun j _ => j-o) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simp only [mem_filter,mem_Ioc] at hj ⊢
    omega
  · intro j hj l hl he
    simp only [mem_filter,mem_Ioc] at hj hl
    omega
  · intro j hj
    rw [mem_Ioc] at hj
    exact ⟨j+o, mem_filter.mpr ⟨mem_Ioc.mpr (by omega),by omega⟩,by omega⟩

private theorem sum_grid_window {ι : Type} {s : Finset ι} {o : ι → ℕ} {N Q : ℕ}
    (ho : ∀ i ∈ s, o i + Q ≤ N) (g : Seq) (h x : ℕ) :
    D (grid s o Q g) N h x = ∑ i ∈ s, D g Q h (x-o i) := by
  unfold D grid
  rw [sum_comm]
  exact sum_congr rfl fun i hi => shift_window (ho i hi) g h x

private theorem window_edges {Q : ℕ} {g : Seq} (hb : mass g Q = 0) (o h x : ℕ)
    (hn : D g Q h (x-o) ≠ 0) (hout : x ∉ Ioc o (o+Q)) : x-h ∈ Ioc o (o+Q) := by
  rw [mem_Ioc] at hout ⊢
  by_contra hne
  by_cases hem : min (x-o) Q ≤ x-o-h
  · have hs : Ioc (x-o-h) (min (x-o) Q) = ∅ := by
      ext j
      simp only [mem_Ioc, notMem_empty, iff_false]
      omega
    exact hn (by simp [D,hs])
  · have hs : Ioc (x-o-h) (min (x-o) Q) = Icc 1 Q := by
      ext j
      rw [mem_Ioc, mem_Icc]
      omega
    exact hn (by rw [D,hs]; exact hb)

private theorem cell_eq {x Q u v : ℕ} (hu : x ∈ Ioc (u*Q) (u*Q+Q))
    (hv : x ∈ Ioc (v*Q) (v*Q+Q)) : u = v := by
  rw [mem_Ioc] at hu hv
  rcases lt_trichotomy u v with h|h|h
  · have h' := Nat.mul_le_mul_right Q (show u+1 ≤ v from h)
    rw [Nat.succ_mul] at h'
    omega
  · exact h
  · have h' := Nat.mul_le_mul_right Q (show v+1 ≤ u from h)
    rw [Nat.succ_mul] at h'
    omega

private theorem class_square {ι : Type} {s : Finset ι} {c w : ι → ℕ}
    (hw : ∀ i ∈ s, (s.filter fun j => c j = c i).card ≤ w i)
    {t : Finset ι} (ht : t ⊆ s) (f : ι → ℝ)
    (hc : ∀ i ∈ t, f i ≠ 0 → ∀ j ∈ t, f j ≠ 0 → c i = c j) :
    (∑ i ∈ t, f i)^2 ≤ ∑ i ∈ t, (w i : ℝ) * (f i)^2 := by
  let z := t.filter fun i => f i ≠ 0
  have hz : z ⊆ t := filter_subset _ _
  have he : (∑ i ∈ t, f i) = ∑ i ∈ z, f i := by
    refine (sum_subset hz ?_).symm
    intro i hi hn
    by_contra hne
    exact hn (mem_filter.mpr ⟨hi,hne⟩)
  have hcard : ∀ i ∈ z, z.card ≤ w i := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    refine le_trans (card_le_card ?_) (hw i (ht hi))
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨ht hj, hc j hj hj' i hi hi'⟩
  have hsq := sum_mul_sq_le_sq_mul_sq z (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hsq
  rw [he]
  refine hsq.trans ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hz (fun _ _ _ => by positivity))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hcard i hi)) (sq_nonneg _)

private theorem window_square {ι : Type} {s : Finset ι} {c w : ι → ℕ}
    {Q : ℕ} {g : Seq} (hbal : mass g Q = 0)
    (hw : ∀ i ∈ s, (s.filter fun j => c j = c i).card ≤ w i) (h x : ℕ) :
    (∑ i ∈ s, D g Q h (x-c i*Q))^2 ≤
      2 * ∑ i ∈ s, (w i : ℝ) * (D g Q h (x-c i*Q))^2 := by
  let f := fun i => D g Q h (x-c i*Q)
  let p := fun i => x ∈ Ioc (c i*Q) (c i*Q+Q)
  let b := fun i => (w i:ℝ) * (f i)^2
  have hp : (∑ i ∈ s.filter p, f i)^2 ≤ ∑ i ∈ s.filter p, b i := by
    refine class_square hw (filter_subset _ _) f ?_
    intro i hi _ j hj _
    exact cell_eq (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hn : (∑ i ∈ s.filter (fun i => ¬p i), f i)^2 ≤
      ∑ i ∈ s.filter (fun i => ¬p i), b i := by
    refine class_square hw (filter_subset _ _) f ?_
    intro i hi hi' j hj hj'
    exact cell_eq (window_edges hbal _ h x hi' (mem_filter.mp hi).2)
      (window_edges hbal _ h x hj' (mem_filter.mp hj).2)
  change (∑ i ∈ s, f i)^2 ≤ 2 * ∑ i ∈ s, b i
  rw [← sum_filter_add_sum_filter_not s p f, ← sum_filter_add_sum_filter_not s p b]
  nlinarith only [hp, hn, sq_nonneg ((∑ i ∈ s.filter p, f i) -
    ∑ i ∈ s.filter (fun i => ¬p i), f i)]

private theorem shifted_bound {Q h : ℕ} {g : Seq} {E : ℝ}
    (hg : ∀ T : Finset ℕ, (∑ x ∈ T, (D g Q h x)^2) ≤ E) (o : ℕ) (s : Finset ℕ) :
    (∑ x ∈ s, (D g Q h (x-o))^2) ≤ E := by
  let t := s.filter fun x => o < x
  have ht : t ⊆ s := filter_subset _ _
  have he : (∑ x ∈ t, (D g Q h (x-o))^2) = ∑ x ∈ s, (D g Q h (x-o))^2 := by
    refine sum_subset ht ?_
    intro x hx hxt
    have hxo : x ≤ o := le_of_not_gt fun hlt => hxt (mem_filter.mpr ⟨hx,hlt⟩)
    simp [D, Nat.sub_eq_zero_of_le hxo]
  rw [← he]
  have hinj : Set.InjOn (fun x => x-o) (↑t : Set ℕ) := by
    intro x hx y hy hxy
    have h₁ : o < x := (mem_filter.mp hx).2
    have h₂ : o < y := (mem_filter.mp hy).2
    change x-o = y-o at hxy
    omega
  have hh := hg (t.image fun x => x-o)
  rw [sum_image hinj] at hh
  exact hh

theorem grid_energy {ι : Type} {s : Finset ι} {c w : ι → ℕ} {N Q h : ℕ}
    {g : Seq} {E : ℝ}
    (ho : ∀ i ∈ s, c i*Q + Q ≤ N)
    (hw : ∀ i ∈ s, (s.filter fun j => c j = c i).card ≤ w i)
    (hbal : mass g Q = 0)
    (hg : ∀ T : Finset ℕ, (∑ x ∈ T, (D g Q h x)^2) ≤ E) :
    (∑ x ∈ Icc 1 (2*N), (D (grid s (fun i => c i*Q) Q g) N h x)^2) ≤
      4 * (∑ i ∈ s, (w i:ℝ)) * E := by
  have he : 0 ≤ E := by simpa using hg ∅
  calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), 2 * ∑ i ∈ s, (w i : ℝ) * (D g Q h (x-c i*Q))^2 := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_grid_window ho]
      exact window_square hbal hw h x
    _ ≤ 2 * ∑ i ∈ s, (w i:ℝ) * E := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro i _
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (shifted_bound hg _ _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_assoc]
      gcongr
      norm_num

end TH
end

-- Our basic sequence is the discrete derivative of paired tents at dyadic widths.
noncomputable section
namespace TH.SeedAux
open Finset
open scoped Classical

structure Pulse where
  c : ℕ
  w : ℕ
  a : ℝ

def ht (p : Pulse) (x : ℕ) : ℝ := p.a * ((p.w - Nat.dist p.c x : ℕ) : ℝ)
def slope (p : Pulse) (x : ℕ) : ℝ := ht p x - ht p (x-1)
def live (p : Pulse) (x : ℕ) : Prop := p.c < x + p.w ∧ x ≤ p.c + p.w

def sheet {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ :=
  ∑ b ∈ s, slope (p b) x
def roof {ι : Type} (s : Finset ι) (p : ι → Pulse) (x : ℕ) : ℝ :=
  ∑ b ∈ s, ht (p b) x
structure Layout {ι : Type} (N : ℕ) (s : Finset ι) (p : ι → Pulse) : Prop where
  box : ∀ b ∈ s, (p b).w ≤ (p b).c ∧ (p b).c + (p b).w ≤ N
  amp : ∀ b ∈ s, 0 ≤ (p b).a ∧ (p b).a ≤ 1
  sep : ∀ b ∈ s, ∀ b' ∈ s, ∀ x, live (p b) x → live (p b') x → b = b'

abbrev Key := ℕ × Bool
def keys (m : ℕ) : Finset Key := range m ×ˢ univ
def blocks (P U : ℕ) (w : ℕ → ℕ) (a : Seq) (b : Key) : Pulse :=
  let i := b.1
  let z := 8 * (i+1) * U
  ⟨if b.2 then P - z + w i else z, w i, a i⟩

theorem live_ht {p : Pulse} {x : ℕ} (h : ht p x ≠ 0) : live p x := by
  have h' : p.w - Nat.dist p.c x ≠ 0 := fun h0 => h (by simp [ht,h0])
  unfold Nat.dist at h'
  unfold live
  omega

theorem live_slope {p : Pulse} {x : ℕ} (h : slope p x ≠ 0) : live p x := by
  by_contra hn
  have ha : p.w - Nat.dist p.c x = 0 := by unfold live at hn; unfold Nat.dist; omega
  have hb : p.w - Nat.dist p.c (x-1) = 0 := by unfold live at hn; unfold Nat.dist; omega
  exact h (by simp [slope,ht,ha,hb])

theorem slope_up {p : Pulse} {x : ℕ} (hx : 1 ≤ x)
    (h1 : p.c < x+p.w) (h2 : x ≤ p.c) : slope p x = p.a := by
  have he : p.w - Nat.dist p.c x = p.w - Nat.dist p.c (x-1) + 1 := by
    unfold Nat.dist
    omega
  rw [slope,ht,ht,he,Nat.cast_add,Nat.cast_one]
  ring

theorem slope_down {p : Pulse} {x : ℕ}
    (h1 : p.c < x) (h2 : x ≤ p.c+p.w) : slope p x = -p.a := by
  have he : p.w - Nat.dist p.c (x-1) = p.w - Nat.dist p.c x + 1 := by
    unfold Nat.dist
    omega
  rw [slope,ht,ht,he,Nat.cast_add,Nat.cast_one]
  ring

variable {ι : Type} {s : Finset ι} {p : ι → Pulse} {N : ℕ}

theorem sheet_eq (s : Finset ι) (p : ι → Pulse) (x : ℕ) :
    sheet s p x = roof s p x - roof s p (x-1) := by
  simp only [sheet,roof,slope,sum_sub_distrib]

theorem roof_zero (L : Layout N s p) : roof s p 0 = 0 := by
  apply sum_eq_zero
  intro b hb
  simp [ht,Nat.dist_zero_right,Nat.sub_eq_zero_of_le (L.box b hb).1]

theorem roof_end (L : Layout N s p) {x : ℕ} (hx : N ≤ x) : roof s p x = 0 := by
  apply sum_eq_zero
  intro b hb
  have hb' := (L.box b hb).2
  have hz : (p b).w - Nat.dist (p b).c x = 0 := by unfold Nat.dist; omega
  simp [ht,hz]

theorem sheet_sum (L : Layout N s p) (t : ℕ) :
    (∑ j ∈ Icc 1 t, sheet s p j) = roof s p t := by
  induction t with
  | zero => simp [roof_zero L]
  | succ t ih =>
    have he : Icc 1 (t+1) = insert (t+1) (Icc 1 t) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp),ih,sheet_eq,Nat.add_sub_cancel]
    ring

theorem prefix_sheet (L : Layout N s p) (t : ℕ) :
    (∑ j ∈ Icc 1 (min N t), sheet s p j) = roof s p t := by
  rw [sheet_sum L]
  rcases le_total t N with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h, roof_end L le_rfl,roof_end L h]

theorem D_sheet (L : Layout N s p) (h x : ℕ) :
    D (sheet s p) N h x = roof s p x - roof s p (x-h) := by
  by_cases hle : x-h ≤ N
  · have hu : Icc 1 (min N x) = (Icc 1 (x-h)) ∪ (Ioc (x-h) (min x N)) := by
      ext i
      simp only [mem_Icc,mem_union,mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 (x-h)) (Ioc (x-h) (min x N)) := by
      rw [disjoint_left]
      intro j hj hj'
      exact (not_lt_of_ge (mem_Icc.mp hj).2) (mem_Ioc.mp hj').1
    have hf := prefix_sheet L x
    rw [hu, sum_union hd, sheet_sum L] at hf
    unfold D
    exact eq_sub_of_add_eq' hf
  · rw [roof_end L (by omega : N ≤ x), roof_end L (by omega : N ≤ x-h), sub_self,D,
      Ioc_eq_empty_of_le (by omega),sum_empty]

theorem bounded_sheet (L : Layout N s p) {x : ℕ} (hx : 1 ≤ x) {B : ℝ}
    (hB : 0 ≤ B) (hmax : ∀ b ∈ s, (p b).a ≤ B) :
    |sheet s p x| ≤ B := by
  by_cases h : ∃ b ∈ s, slope (p b) x ≠ 0
  · obtain ⟨b,hb,hx'⟩ := h
    have hl := live_slope hx'
    have ht' : sheet s p x = slope (p b) x := by
      apply sum_eq_single_of_mem b hb
      intro y hy hne
      by_contra hny
      exact hne (L.sep y hy b hb x (live_slope hny) hl)
    rw [ht']
    have hm := L.amp b hb
    rcases le_or_gt x (p b).c with hc|hc
    · rw [slope_up hx hl.1 hc, abs_of_nonneg hm.1]
      exact hmax b hb
    · rw [slope_down hc hl.2, abs_neg, abs_of_nonneg hm.1]
      exact hmax b hb
  · push Not at h
    unfold sheet
    rw [sum_eq_zero h]
    exact (abs_zero).le.trans hB

def band (p : Pulse) (h : ℕ) : Finset ℕ :=
  Ioc (p.c-p.w) (p.c+p.w) ∪ Ioc (p.c-p.w+h) (p.c+p.w+h)

theorem band_card (p : Pulse) (h : ℕ) : (band p h).card ≤ 4*p.w := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Ioc,Nat.card_Ioc]
  omega

def inc (p : Pulse) (h x : ℕ) := ht p x - ht p (x-h)

theorem inc_in_band {p : Pulse} (hp : p.w ≤ p.c) {h x : ℕ}
    (hh : inc p h x ≠ 0) : x ∈ band p h := by
  simp only [band,mem_union,mem_Ioc]
  by_cases he : ht p x = 0
  · have hn : ht p (x-h) ≠ 0 := fun hz => hh (by simp [inc,he,hz])
    have hl := live_ht hn
    unfold live at hl
    omega
  have hl := live_ht he
  unfold live at hl
  omega

theorem inc_bound {p : Pulse} (ha : 0 ≤ p.a) (h x : ℕ) :
    |inc p h x| ≤ p.a * (min (h:ℝ) p.w) := by
  let u := p.w - Nat.dist p.c x
  let v := p.w - Nat.dist p.c (x-h)
  have he : inc p h x = p.a * ((u:ℝ)-(v:ℝ)) := by
    rw [mul_sub]
    rfl
  rw [he,abs_mul,abs_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  have h₁ : u ≤ h+v := by unfold u v Nat.dist; omega
  have h₂ : v ≤ h+u := by unfold u v Nat.dist; omega
  have h₃ : u ≤ p.w := Nat.sub_le _ _
  have h₄ : v ≤ p.w := Nat.sub_le _ _
  have a₁ : (u:ℝ) ≤ h+(v:ℝ) := by exact_mod_cast h₁
  have a₂ : (v:ℝ) ≤ h+(u:ℝ) := by exact_mod_cast h₂
  have a₃ : (u:ℝ) ≤ p.w := by exact_mod_cast h₃
  have a₄ : (v:ℝ) ≤ p.w := by exact_mod_cast h₄
  have h₅ : 0 ≤ (u:ℝ) := Nat.cast_nonneg _
  have h₆ : 0 ≤ (v:ℝ) := Nat.cast_nonneg _
  rw [le_min_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem inc_energy {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a) (h : ℕ) (T : Finset ℕ) :
    (∑ x ∈ T, inc p h x ^ 2) ≤ 4 * (p.w:ℝ) * (p.a * min (h:ℝ) p.w)^2 := by
  calc
    _ = ∑ x ∈ T ∩ band p h, inc p h x ^ 2 := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hb
      have hz : inc p h x = 0 := by
        by_contra hne
        exact hb (mem_inter.mpr ⟨hx,inc_in_band hp hne⟩)
      simp [hz]
    _ ≤ ∑ _x ∈ T ∩ band p h, (p.a * min (h:ℝ) p.w)^2 := by
      apply sum_le_sum
      intro x _
      exact sq_le_sq.mpr ((inc_bound ha h x).trans (le_abs_self _))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_le_card inter_subset_right).trans (band_card p h)

theorem D_expand (L : Layout N s p) (h x : ℕ) :
    D (sheet s p) N h x = ∑ b ∈ s, inc (p b) h x := by
  simp only [D_sheet L, roof, inc, sum_sub_distrib]

theorem D_local_sq (L : Layout N s p) (h x : ℕ) :
    (D (sheet s p) N h x)^2 ≤ 2 * ∑ b ∈ s, inc (p b) h x ^ 2 := by
  let T := s.filter fun b => inc (p b) h x ≠ 0
  let B := fun y => s.filter fun b => ht (p b) y ≠ 0
  have hb (y : ℕ) : (B y).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    exact L.sep i hi j hj _ (live_ht h₁) (live_ht h₂)
  have hT : T ⊆ B x ∪ B (x-h) := by
    intro b hbt
    obtain ⟨hbs,hne⟩ := mem_filter.mp hbt
    simp only [mem_union,B,mem_filter,hbs,true_and]
    by_contra! hz
    exact hne (by simp [inc,hz.1,hz.2])
  have hc : (T.card : ℝ) ≤ 2 := by
    have ht' := (card_le_card hT).trans ((card_union_le _ _).trans (Nat.add_le_add (hb x) (hb (x-h))))
    exact_mod_cast ht'
  rw [D_expand L]
  calc
    _ = (∑ b ∈ T, inc (p b) h x)^2 := by
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro b hb' ht'
      by_contra hn
      exact ht' (mem_filter.mpr ⟨hb',hn⟩)
    _ ≤ (T.card : ℝ) * ∑ b ∈ T, inc (p b) h x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply mul_le_mul hc _ (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

theorem D_energy (L : Layout N s p) (h : ℕ) (T : Finset ℕ) :
    (∑ x ∈ T, (D (sheet s p) N h x)^2) ≤
      ∑ b ∈ s, 8 * ((p b).w:ℝ) * ((p b).a * min (h:ℝ) (p b).w)^2 := by
  apply (sum_le_sum (s:=T) (fun x _ => D_local_sq L h x)).trans
  rw [← mul_sum,sum_comm,mul_sum]
  apply sum_le_sum
  intro b hb
  have ht' := inc_energy (L.box b hb).1 (L.amp b hb).1 h T
  exact (mul_le_mul_of_nonneg_left ht' (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

def harmonic (h d : ℝ) : ℝ := h*d/(h+d)

theorem harmonic_step {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    (min h d)^2 / d ≤ 6 * (harmonic h (2*d) - harmonic h d) := by
  have he : harmonic h (2*d) - harmonic h d = d*h^2/((h+d)*(h+2*d)) := by
    unfold harmonic
    field_simp
    ring
  rw [he, ← mul_div_assoc,div_le_div_iff₀ hd (by positivity)]
  rcases le_total h d with hle|hle
  · rw [min_eq_left hle]
    calc
      _ ≤ h^2 * ((d+d)*(d+2*d)) := by gcongr
      _ = _ := by ring
  · rw [min_eq_right hle]
    calc
      _ ≤ d^2 * ((h+h)*(h+2*h)) := by gcongr
      _ = _ := by ring

theorem harmonic_le {h d : ℝ} (hh : 0 < h) (hd : 0 < d) :
    harmonic h d ≤ min h d := by
  rw [harmonic,le_min_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith [sq_nonneg d,sq_nonneg h]

theorem dyadic_sum {w : ℕ → ℕ} (m : ℕ) (hw : ∀ i, 0 < w i)
    (hw' : ∀ i, w (i+1) = 2*w i) {h : ℝ} (hh : 0 < h) :
    (∑ i ∈ range m, (min h (w i:ℝ))^2 / (w i:ℝ)) ≤ 6 * min h (w m:ℝ) := by
  let f := fun i : ℕ => harmonic h (w i)
  have hp (i : ℕ) : 0 < (w i:ℝ) := by exact_mod_cast hw i
  calc
    _ ≤ ∑ i ∈ range m, 6 * (f (i+1) - f i) := by
      apply sum_le_sum
      intro i _
      simp only [f, hw' i,Nat.cast_mul,Nat.cast_ofNat]
      exact harmonic_step hh (hp _)
    _ = 6*(f m-f 0) := by rw [← mul_sum,sum_range_sub]
    _ ≤ _ := by
      have hz : 0 ≤ f 0 := by
        have := hp 0
        unfold f harmonic
        positivity
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hz).trans
        (harmonic_le hh (hp m))) (by norm_num)

theorem keys_sum (m : ℕ) (f : ℕ → ℝ) :
    (∑ b ∈ keys m, f b.1) = 2*∑ i ∈ range m, f i := by
  simp only [keys, sum_product]
  simp [sum_const,nsmul_eq_mul, ← mul_sum]

theorem keys_energy {m N P U : ℕ} {w : ℕ → ℕ} {a : Seq} {Z : ℝ}
    (L : Layout N (keys m) (blocks P U w a))
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, w (i+1) = 2*w i)
    (ha : ∀ i, a i * (w i:ℝ) = Z) {h : ℕ} (hh : 1 ≤ h) (T : Finset ℕ) :
    (∑ x ∈ T, (D (sheet (keys m) (blocks P U w a)) N h x)^2) ≤
      96 * Z^2 * min (h:ℝ) (w m:ℝ) := by
  apply (D_energy L h T).trans
  let f := fun i : ℕ => 8 * (w i:ℝ) * (a i * min (h:ℝ) (w i:ℝ))^2
  change (∑ b ∈ keys m, f b.1) ≤ _
  rw [keys_sum]
  have he (i : ℕ) : f i = 8 * Z^2 * ((min (h:ℝ) (w i:ℝ))^2 / (w i:ℝ)) := by
    have hp : 0 < (w i:ℝ) := by exact_mod_cast hw i
    unfold f
    rw [← ha i]
    field_simp
  simp_rw [he]
  rw [← mul_sum]
  have ht' := dyadic_sum m hw hw' (show 0 < (h:ℝ) by exact_mod_cast Nat.lt_of_succ_le hh)
  calc
    _ ≤ 2 * (8*Z^2*(6 * min (h:ℝ) (w m:ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by ring

theorem pulse_abs {p : Pulse} (hp : p.w ≤ p.c) (ha : 0 ≤ p.a) (T : Finset ℕ) :
    (∑ x ∈ T, |slope p x|) ≤ 2 * (p.a * p.w) := by
  let I := Ioc (p.c-p.w) (p.c+p.w)
  calc
    _ = ∑ x ∈ T ∩ I, |slope p x| := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hn
      apply abs_eq_zero.mpr
      by_contra he
      apply hn
      have hl := live_slope he
      unfold live at hl
      exact mem_inter.mpr ⟨hx,mem_Ioc.mpr (by omega)⟩
    _ ≤ ∑ _x ∈ T ∩ I, p.a := by
      apply sum_le_sum
      intro x _
      exact (inc_bound ha 1 x).trans (by simp; nlinarith [min_le_left (1 : ℝ) (p.w:ℝ)])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hc : ((T ∩ I).card : ℝ) ≤ 2 * p.w := by
        have hi : I.card ≤ 2*p.w := by rw [Nat.card_Ioc]; omega
        exact_mod_cast (card_le_card inter_subset_right).trans hi
      exact (mul_le_mul_of_nonneg_right hc ha).trans_eq (by ring)

theorem keys_abs {m N P U : ℕ} {w : ℕ → ℕ} {a : Seq} {Z : ℝ}
    (L : Layout N (keys m) (blocks P U w a))
    (ha : ∀ i, a i * (w i:ℝ) = Z) :
    norm1 (sheet (keys m) (blocks P U w a)) N ≤ 4 * m * Z := by
  unfold norm1 sheet
  refine (sum_le_sum (fun x _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _b ∈ keys m, 2 * Z := by
      apply sum_le_sum
      intro b hb
      exact (pulse_abs (L.box b hb).1 (L.amp b hb).1 _).trans_eq (congrArg (2 * ·) (ha b.1))
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      simp [keys]
      ring

end TH.SeedAux
end

-- Balance, amplitudes, and a large triangular sum within one cell.
noncomputable section
namespace TH.SeedAux
open Finset
open scoped Classical

private theorem slot_bounds {m P U i : ℕ} (hP : 64*(m+1)*U ≤ P) (hi : i < m) :
    8*U ≤ 8*(i+1)*U ∧ 8*(8*(i+1)*U) ≤ P := by
  constructor
  · exact Nat.mul_le_mul_right U (by omega)
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right U (show 64*(i+1) ≤ 64*(m+1) by omega)).trans hP

private theorem slot_unique {U i j : ℕ} (hU : 0 < U)
    (h₁ : 8*(i+1)*U ≤ 8*(j+1)*U + 4*U) (h₂ : 8*(j+1)*U ≤ 8*(i+1)*U + 4*U) :
    i = j := by
  have gap (u v : ℕ) (huv : u < v) : 8*(u+1)*U + 8*U ≤ 8*(v+1)*U := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rcases lt_trichotomy i j with h|h|h
  · have := gap i j h
    omega
  · exact h
  · have := gap j i h
    omega

variable {m P U : ℕ} {w : ℕ → ℕ} {a : Seq}

theorem peak_layout (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1) :
    Layout P (keys m) (blocks P U w a) := by
  constructor
  · rintro ⟨i,b⟩ hb
    simp [keys] at hb
    have hi := slot_bounds hP hb
    have wi := hw i hb
    cases b <;> simp [blocks] <;> omega
  · rintro ⟨i,b⟩ hb
    simp [keys] at hb
    exact ha i hb
  · rintro ⟨i,b⟩ hb ⟨j,c⟩ hc x hx hy
    simp [keys] at hb hc
    have hi := slot_bounds hP hb
    have hj := slot_bounds hP hc
    have wi := hw i hb
    have wj := hw j hc
    cases b <;> cases c <;> simp [blocks,live] at hx hy ⊢
    · exact slot_unique hU (by omega) (by omega)
    · omega
    · omega
    · exact slot_unique hU (by omega) (by omega)

private theorem meet_at_peak (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m)
    {x y : ℕ} (hxy : x + y = P) (hx : live (blocks P U w a b) x)
    (hy : live (blocks P U w a c) y) : x ≤ (blocks P U w a b).c := by
  rcases b with ⟨i,b⟩
  rcases c with ⟨j,c⟩
  simp [keys] at hb hc
  have hi := slot_bounds hP hb
  have hj := slot_bounds hP hc
  have wi := hw i hb
  have wj := hw j hc
  cases b <;> cases c <;> simp [blocks,live] at hx hy ⊢
  · omega
  · have h : i = j := slot_unique hU (by omega) (by omega)
    subst j
    omega
  · have h : i = j := slot_unique hU (by omega) (by omega)
    subst j
    omega
  · omega

private theorem peak_term_nonneg (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1)
    {b c : Key} (hb : b ∈ keys m) (hc : c ∈ keys m)
    {x : ℕ} (hx : x ∈ Icc 1 (P)) :
    0 ≤ slope (blocks P U w a b) x * ht (blocks P U w a c) (P-x) := by
  by_cases hs : slope (blocks P U w a b) x = 0
  · simp [hs]
  by_cases ht' : ht (blocks P U w a c) (P-x) = 0
  · simp [ht']
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  have he := meet_at_peak hU hP hw hb hc (Nat.add_sub_of_le hx2) (live_slope hs) (live_ht ht')
  rw [slope_up hx1 (live_slope hs).1 he, ht]
  have L := peak_layout hU hP hw ha
  exact mul_nonneg (L.amp _ hb).1 (mul_nonneg (L.amp _ hc).1 (Nat.cast_nonneg _))

private theorem rising_sum {p q : Pulse} {t : ℕ} {f : ℕ → ℝ}
    (hw : 2 ≤ p.w) (hp : p.w ≤ p.c) (hc : p.c ≤ t)
    (he : p.c + q.c = t + p.w) (hq : q.w = p.w) (ha : q.a = p.a)
    (hf : ∀ x ∈ Icc 1 t, 0 ≤ f x)
    (hl : ∀ x ∈ Icc 1 t, slope p x * ht q (t-x) ≤ f x) :
    (p.a * p.w)^2 / 8 ≤ ∑ x ∈ Icc 1 t, f x := by
  let D := Ioc (p.c-p.w) (p.c-(p.w+1)/2)
  have hd : D ⊆ Icc 1 t := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
    exact mem_Icc.mpr (by omega)
  have hcard : (p.w : ℝ) ≤ 4*D.card := by
    have : p.w ≤ 4*D.card := by rw [Nat.card_Ioc]; omega
    exact_mod_cast this
  calc
    _ ≤ (D.card : ℝ) * (p.a^2 * p.w / 2) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcard (show 0 ≤ p.a^2 * p.w by positivity)]
    _ = ∑ _x ∈ D, p.a^2 * p.w / 2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ D, f x := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (hl x (hd hx))
      obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
      have hl' : p.w - Nat.dist q.c (t-x) = p.c-x := by
        unfold Nat.dist
        omega
      rw [slope_up (by omega) (by omega) (by omega), ht, hq, ha, hl']
      have hxw : (p.w : ℝ) ≤ 2 * ((p.c-x : ℕ) : ℝ) := by
        exact_mod_cast (show p.w ≤ 2*(p.c-x) by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hxw (sq_nonneg p.a)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hd fun x hx _ => hf x hx

theorem peak_lower {Z : ℝ} (hU : 0 < U) (hP : 64*(m+1)*U ≤ P)
    (hw : ∀ i < m, 2 ≤ w i ∧ w i ≤ U) (ha : ∀ i < m, 0 ≤ a i ∧ a i ≤ 1)
    (hz : ∀ i < m, a i * (w i : ℝ) = Z) :
    (m:ℝ)*Z^2 / 8 ≤ S (sheet (keys m) (blocks P U w a)) P P := by
  let f (b : Key) (x : ℕ) := slope (blocks P U w a b) x *
    roof (keys m) (blocks P U w a) (P-x)
  let first : Finset Key := range m ×ˢ {false}
  have hsub : first ⊆ keys m := by
    rintro ⟨i,b⟩ hb
    simp [first] at hb
    simp [keys,hb.1]
  have L := peak_layout hU hP hw ha
  have hf (b : Key) (hb : b ∈ keys m) (x : ℕ) (hx : x ∈ Icc 1 P) :
      0 ≤ f b x := by
    simp only [f,roof,mul_sum]
    exact sum_nonneg fun c hc => peak_term_nonneg hU hP hw ha hb hc hx
  have he : S (sheet (keys m) (blocks P U w a)) P P =
      ∑ b ∈ keys m, ∑ x ∈ Icc 1 P, f b x := by
    rw [S]
    simp_rw [prefix_sheet L]
    rw [min_self]
    simp only [sheet,sum_mul]
    exact sum_comm
  rw [he]
  calc
    _ = ∑ _b ∈ first, Z^2 / 8 := by
      rw [sum_const,nsmul_eq_mul]
      simp only [first,card_product,card_range,card_singleton,mul_one]
      ring
    _ ≤ ∑ b ∈ first, ∑ x ∈ Icc 1 P, f b x := by
      apply sum_le_sum
      rintro ⟨i,b⟩ hb
      have hb' := hsub hb
      simp [first] at hb
      obtain ⟨hi,rfl⟩ := hb
      have hc : (i,true) ∈ keys m := by simp [keys,hi]
      have hs := slot_bounds hP hi
      rw [← hz i hi]
      refine rising_sum (p := blocks P U w a (i,false))
        (q := blocks P U w a (i,true)) (hw i hi).1 (L.box _ hb').1
        (by simp [blocks]; omega) (by simp [blocks]; omega) rfl rfl (hf _ hb') ?_
      intro x hx
      simp only [f,roof,mul_sum]
      exact single_le_sum (fun c hc' => peak_term_nonneg hU hP hw ha hb' hc' hx) hc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => sum_nonneg (hf b hb)

end TH.SeedAux

namespace TH
open Finset SeedAux

theorem seed_exists {m e : ℕ} (hm : 6 ≤ m) (he : 12*m ≤ e) :
    ∃ g : Seq, Seed m e g := by
  let w (i : ℕ) : ℕ := 2^(2*e-9*m+i)
  let a (i : ℕ) : ℝ := Z e / (w i : ℝ)
  have hwp (i : ℕ) : 0 < w i := by unfold w; positivity
  have hwr (i : ℕ) : 0 < (w i : ℝ) := by exact_mod_cast hwp i
  have hz : 0 < Z e := by unfold Z; positivity
  have hcap : w m = capW m e := by
    unfold w capW
    rw [show 2*e-9*m+m = 2*e-8*m by omega]
  have hP : 64*(m+1)*w m ≤ cell m e := by
    have hu : 64 ≤ 2^m := Nat.pow_le_pow_right (n:=2) (by decide) hm
    have hv : m+1 ≤ 2^m := m.lt_two_pow_self
    refine (Nat.mul_le_mul_right (w m) (Nat.mul_le_mul hu hv)).trans ?_
    unfold w cell
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hw (i : ℕ) (hi : i < m) : 2 ≤ w i ∧ w i ≤ w m := by
    unfold w
    constructor
    · simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ 2*e-9*m+i by omega)
    · exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd (i : ℕ) : w (i+1) = 2*w i := by
    unfold w
    rw [← add_assoc,pow_succ,Nat.mul_comm]
  have hat (i : ℕ) : a i * w i = Z e := div_mul_cancel₀ _ (hwr i).ne'
  have hmax (i : ℕ) : a i ≤ (2:ℝ)^(9*m) / Z e := by
    apply (div_le_div_iff₀ (hwr i) hz).mpr
    unfold Z w
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha (i : ℕ) (_hi : i < m) : 0 ≤ a i ∧ a i ≤ 1 := by
    refine ⟨div_nonneg hz.le (hwr i).le, (hmax i).trans ((div_le_one hz).mpr ?_)⟩
    exact pow_le_pow_right₀ (by norm_num) (show 9*m ≤ e by omega)
  have L := peak_layout (hwp m) hP hw ha
  refine ⟨sheet (keys m) (blocks (cell m e) (w m) w a), ?_, ?_, ?_, ?_, ?_⟩
  · exact (sheet_sum L _).trans (roof_end L le_rfl)
  · intro x hx
    exact bounded_sheet L (mem_Icc.mp hx).1 (by positivity) (fun b _ => hmax b.1)
  · exact keys_abs L hat
  · exact peak_lower (hwp m) hP hw ha (fun i _ => hat i)
  · intro h hh T
    rw [← hcap]
    exact keys_energy L hwp hd hat hh T

end TH
end

-- A symmetric boundary factor fixes the two endpoints.
noncomputable section
namespace TH
open Finset
open scoped Classical

def spanW (m Q : ℕ) : ℕ := (zones m - topTag m)*Q

def flank (W : ℕ) : Seq := fun x =>
  if x = 1 ∨ x = W then 1 else if x = 2 ∨ x = W-1 then -1 else 0

def rim (m Q : ℕ) : Seq :=
  grid (range m) (fun i => tag i*Q) (spanW m Q) (flank (spanW m Q))

theorem rev_flank {W : ℕ} (hW : 4 ≤ W) : rev W (flank W) = flank W := by
  funext x
  unfold rev flank
  split_ifs <;> first | rfl | omega

private theorem flank_support {W o x : ℕ} (hW : 4 ≤ W)
    (hn : slide o W (flank W) x ≠ 0) :
    (o < x ∧ x ≤ o+2) ∨ (o+W-1 ≤ x ∧ x ≤ o+W) := by
  unfold slide flank at hn
  split_ifs at hn <;> first | contradiction | omega

private theorem flank_sums {W o N : ℕ} (hW : 4 ≤ W) (ho : o + W ≤ N) :
    (∑ x ∈ Icc 1 N, slide o W (flank W) x) = 0 ∧
    (∑ x ∈ Icc 1 N, |slide o W (flank W) x|) = 4 := by
  let δ (i x : ℕ) : ℝ := if x = i then 1 else 0
  have hs (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) :
      (∑ x ∈ Icc 1 N, δ i x) = 1 := by simp [δ,hi,hi']
  have h1 := hs (o+1) (by omega) (by omega)
  have h2 := hs (o+2) (by omega) (by omega)
  have h3 := hs (o+W-1) (by omega) (by omega)
  have h4 := hs (o+W) (by omega) (by omega)
  have he (x : ℕ) : slide o W (flank W) x =
      δ (o+1) x - δ (o+2) x - δ (o+W-1) x + δ (o+W) x ∧
      |slide o W (flank W) x| =
      δ (o+1) x + δ (o+2) x + δ (o+W-1) x + δ (o+W) x := by
    unfold slide flank δ
    split_ifs <;> first | omega | norm_num
  constructor
  · simp only [fun x => (he x).1, sum_add_distrib, sum_sub_distrib, h1,h2,h3,h4]
    norm_num
  · simp only [fun x => (he x).2, sum_add_distrib, h1,h2,h3,h4]
    norm_num

theorem rim_facts {m Q : ℕ} (hm : 6 ≤ m) (hq : 4 ≤ Q) :
    rim m Q 1 = 1 ∧ rim m Q (zones m * Q) = 1 ∧ mass (rim m Q) (zones m * Q) = 0 ∧
    norm1 (rim m Q) (zones m * Q) ≤ 4*m ∧ (∀ x, |rim m Q x| ≤ 1) ∧
    (∀ x, (topTag m+1)*Q < x → x ≤ (zones m - (topTag m+1))*Q → rim m Q x = 0) := by
  let W := spanW m Q
  let T := topTag m * Q
  let v (i : ℕ) := slide (tag i * Q) W (flank W)
  have hr := zones_room hm
  have hw : T + Q ≤ W := by
    unfold T W spanW
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hW : 4 ≤ W := by omega
  have ht : T + W = zones m * Q := by
    unfold T W spanW
    rw [← Nat.add_mul,Nat.add_sub_of_le (by omega)]
  have off (i : ℕ) (hi : i ∈ range m) : tag i * Q ≤ T :=
    Nat.mul_le_mul_right Q (tag_top (mem_range.mp hi))
  have sep (i j : ℕ) (hij : i < j) : tag i * Q + 4 ≤ tag j * Q := by
    have hs := Nat.mul_le_mul_right Q (show tag i+1 ≤ tag j from tag_strict hij)
    rw [Nat.succ_mul] at hs
    omega
  have single (i : ℕ) (hi : i ∈ range m) (x : ℕ) (hn : v i x ≠ 0) :
      rim m Q x = v i x := by
    change (∑ j ∈ range m, v j x) = v i x
    apply sum_eq_single_of_mem i hi
    intro j hj hne
    by_contra hjx
    have h1 := flank_support hW hn
    have h2 := flank_support hW hjx
    have oi := off i hi
    have oj := off j hj
    rcases lt_or_gt_of_ne hne with h|h
    · have := sep j i h
      omega
    · have := sep i j h
      omega
  have sums (i : ℕ) (hi : i ∈ range m) :=
    flank_sums (o := tag i * Q) (N := zones m * Q) hW (by have := off i hi; omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h : v 0 1 = 1 := by simp [v,tag,slide,flank,show 1 ≤ W by omega]
    exact (single 0 (mem_range.mpr (by omega)) 1 (by rw [h]; norm_num)).trans h
  · have h : v (m-1) (zones m * Q) = 1 := by
      rw [← ht]
      change slide T W (flank W) (T+W) = 1
      simp [slide,flank,show 0 < W by omega]
    exact (single (m-1) (mem_range.mpr (by omega)) _ (by rw [h]; norm_num)).trans h
  · unfold mass rim grid
    rw [sum_comm]
    exact sum_eq_zero fun i hi => (sums i hi).1
  · unfold norm1 rim grid
    refine (sum_le_sum (fun x _ => abs_sum_le_sum_abs _ _)).trans ?_
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ range m, (4 : ℝ) := sum_le_sum fun i hi => (sums i hi).2.le
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,mul_comm]
  · intro x
    by_cases h : ∃ i ∈ range m, v i x ≠ 0
    · obtain ⟨i,hi,hx⟩ := h
      rw [single i hi x hx]
      unfold v slide flank
      split_ifs <;> norm_num
    · push Not at h
      have hz : rim m Q x = 0 := sum_eq_zero h
      simp [hz]
  · intro x hx hx'
    have hL : T + Q < x := by rwa [Nat.succ_mul] at hx
    have hR : x + Q ≤ W := by
      have he := Nat.mul_le_mul_right Q (show zones m - (topTag m+1) + 1 ≤ zones m - topTag m
        by omega)
      rw [Nat.succ_mul] at he
      exact (Nat.add_le_add_right hx' Q).trans he
    unfold rim grid
    apply sum_eq_zero
    intro i hi
    by_contra hn
    have hs := flank_support (o:=tag i * Q) hW hn
    have := off i hi
    omega

end TH
end

noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem shift_grid {m W Q : ℕ} {p : ℕ → ℕ}
    (hp : ∀ j ∈ range m, p j + Q ≤ W)
    (u : ℕ) (g : Seq) (x : ℕ) :
    slide u W (grid (range m) p Q g) x =
      ∑ j ∈ range m, slide (u + p j) Q g x := by
  by_cases hx : u < x ∧ x ≤ u+W
  · rw [slide, ite_eq_left hx, grid]
    refine sum_congr rfl ?_
    intro j _
    have he : (p j < x-u ∧ x-u ≤ p j + Q) ↔
        (u + p j < x ∧ x ≤ u + p j + Q) := by omega
    simp only [slide,he,Nat.sub_sub]
  · rw [slide, ite_eq_right hx]
    symm
    refine sum_eq_zero ?_
    intro j hj
    have := hp j hj
    exact ite_eq_right (by omega : ¬ (u + p j < x ∧ x ≤ u + p j + Q))

private theorem compose_rim {m Q : ℕ} {p : ℕ → ℕ} {c : Idx → ℕ}
    (hp : ∀ j ∈ range m, p j + Q ≤ spanW m Q)
    (hc : ∀ i j, tag i * Q + p j = c (i,j) * Q) (g : Seq) :
    rim m Q + grid (pairs m) (fun b => c b * Q) Q g =
      grid (range m) (fun i => tag i*Q) (spanW m Q)
        (flank (spanW m Q) + grid (range m) p Q g) := by
  funext x
  rw [Pi.add_apply, rim, grid, grid, pairs, sum_product, ← sum_add_distrib, grid]
  refine sum_congr rfl ?_
  intro i _
  simp_rw [← hc]
  rw [← shift_grid hp]
  unfold slide
  rw [Pi.add_apply]
  split <;> simp

private theorem reflect_inner {m W Q : ℕ} {p q : ℕ → ℕ} (hW : 4 ≤ W)
    (he : ∀ j ∈ range m, p j + Q + q j = W) (g : Seq) :
    rev W (flank W + grid (range m) p Q g) =
      flank W + grid (range m) q Q (rev Q g) := by
  funext x
  change rev W (flank W) x + (∑ j ∈ range m, slide (p j) Q g (W+1-x)) =
    flank W x + ∑ j ∈ range m, slide (q j) Q (rev Q g) x
  rw [rev_flank hW]
  apply congrArg (fun y => flank W x + y)
  refine sum_congr rfl ?_
  intro j hj
  have := he j hj
  have hx : (p j < W+1-x ∧ W+1-x ≤ p j + Q) ↔ (q j < x ∧ x ≤ q j + Q) := by omega
  simp only [slide,hx]
  split
  · rw [rev, show W+1-x-p j = Q+1-(x-q j) by omega]
  · rfl

theorem same_C {m Q : ℕ} (hm : 6 ≤ m) (hq : 4 ≤ Q) (g : Seq) (k : ℕ) :
    C (rim m Q + grid (pairs m) (fun b => forward m b * Q) Q g) (zones m*Q) k =
    C (rim m Q + grid (pairs m) (fun b => backward m b * Q) Q (rev Q g)) (zones m*Q) k := by
  let p (j : ℕ) := (startL m + (topTag m - tag j)) * Q
  let q (j : ℕ) := (startR m + tag j) * Q
  have hz := zones_room hm
  have hw : 4 ≤ spanW m Q := by
    exact hq.trans (Nat.le_mul_of_pos_left Q (by omega : 0 < zones m - topTag m))
  have he : ∀ j ∈ range m, p j + Q + q j = spanW m Q := by
    intro j hj
    have := tag_top (mem_range.mp hj)
    unfold p q spanW startL startR
    rw [← Nat.succ_mul, ← Nat.add_mul]
    congr 1
    omega
  have hp : ∀ j ∈ range m, p j + Q ≤ spanW m Q := by
    intro j hj
    have := he j hj
    omega
  have hq' : ∀ j ∈ range m, q j + Q ≤ spanW m Q := by
    intro j hj
    have := he j hj
    omega
  have ho : ∀ i ∈ range m, tag i*Q + spanW m Q ≤ zones m * Q := by
    intro i hi
    have := tag_top (mem_range.mp hi)
    unfold spanW
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hf : ∀ i j, tag i*Q + p j = forward m (i,j)*Q := by
    intro i j
    simp only [forward,p]
    ring
  have hb : ∀ i j, tag i*Q + q j = backward m (i,j)*Q := by
    intro i j
    simp only [backward,q]
    ring
  rw [compose_rim hp hf,compose_rim hq' hb,grid_flip ho,reflect_inner hw he]

end TH
end

-- Expand triangular sums over pairs of translates.
noncomputable section
namespace TH
open Finset
open scoped Classical

def test (t i j : ℕ) : ℝ := if i+j ≤ t then 1 else 0
def tri (a b : Seq) (N t : ℕ) : ℝ :=
  ∑ i ∈ Icc 1 N, a i * ∑ j ∈ Icc 1 N, b j * test t i j

theorem tri_self (a : Seq) (N t : ℕ) : tri a a N t = S a N t := by
  have he (i : ℕ) :
      (∑ j ∈ Icc 1 N, a j * test t i j) = ∑ j ∈ Icc 1 (min N (t-i)), a j := by
    have hs : ((Icc 1 N).filter fun j => i+j ≤ t) = Icc 1 (min N (t-i)) := by
      ext j
      simp only [mem_filter,mem_Icc]
      omega
    rw [← hs,sum_filter]
    simp [test,mul_ite]
  unfold tri S
  simp_rw [he]
  symm
  apply sum_subset
  · intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  intro i hi hn
  simp only [mem_Icc] at hi hn
  simp [show t-i=0 by omega]

theorem tri_bound (a b : Seq) (N t : ℕ) : |tri a b N t| ≤ norm1 a N * norm1 b N := by
  unfold tri norm1
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  unfold test
  split <;> simp

theorem tri_error (a b : Seq) (N t : ℕ) :
    |S (a+b) N t - S b N t| ≤ norm1 a N ^ 2 + 2 * norm1 a N * norm1 b N := by
  have he : S (a+b) N t - S b N t = tri a a N t + tri a b N t + tri b a N t := by
    rw [← tri_self,← tri_self]
    simp only [tri,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (tri_bound b a N t)).trans
  apply (add_le_add (add_le_add (tri_bound a a N t) (tri_bound a b N t)) le_rfl).trans_eq
  ring

theorem tri_full {g : Seq} {Q t : ℕ} (hb : mass g Q = 0) (ht : 2*Q ≤ t) :
    S g Q t = 0 := by
  rw [← tri_self,tri]
  apply sum_eq_zero
  intro i hi
  have hh : (∑ j ∈ Icc 1 Q, g j * test t i j) = mass g Q := by
    apply sum_congr rfl
    intro j hj
    simp only [mem_Icc] at hi hj
    rw [test,ite_eq_left (by omega),mul_one]
  rw [hh,hb,mul_zero]

theorem slide_eval {N o Q : ℕ} (ho : o+Q ≤ N) (g u : Seq) :
    (∑ x ∈ Icc 1 N, slide o Q g x * u x) =
    ∑ i ∈ Icc 1 Q, g i * u (o+i) := by
  calc
    _ = ∑ x ∈ Ioc o (o+Q), slide o Q g x * u x := by
      symm
      apply sum_subset
      · intro x hx
        simp only [mem_Ioc,mem_Icc] at hx ⊢
        omega
      intro x hx hn
      rw [mem_Ioc] at hn
      simp [slide,hn]
    _ = _ := by
      symm
      apply sum_bij (fun i _ => o+i)
      · intro i hi
        simp only [mem_Ioc,mem_Icc] at hi ⊢
        omega
      · intro i _ j _ h
        omega
      · intro x hx
        simp only [mem_Ioc] at hx
        exact ⟨x-o,mem_Icc.mpr (by omega),by omega⟩
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      rw [slide, ite_eq_left (by omega),Nat.add_sub_cancel_left]

variable {ι : Type} {s : Finset ι} {o : ι → ℕ} {Q N : ℕ}

theorem grid_eval (ho : ∀ i ∈ s, o i+Q ≤ N) (g u : Seq) :
    (∑ x ∈ Icc 1 N, grid s o Q g x * u x) =
    ∑ i ∈ s, ∑ j ∈ Icc 1 Q, g j * u (o i+j) := by
  simp only [grid,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => slide_eval (ho i hi) g u

theorem mass_grid (ho : ∀ i ∈ s, o i+Q ≤ N) {g : Seq} (hb : mass g Q = 0) :
    mass (grid s o Q g) N = 0 := by
  have he := grid_eval ho g (fun _ => 1)
  unfold mass at hb ⊢
  simpa [hb] using he

theorem norm1_grid (ho : ∀ i ∈ s, o i+Q ≤ N) (g : Seq) :
    norm1 (grid s o Q g) N ≤ s.card * norm1 g Q := by
  have he := grid_eval ho (fun i => |g i|) (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at he
  unfold norm1
  rw [← he]
  apply sum_le_sum
  intro x _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  unfold slide
  split <;> simp

theorem S_grid (ho : ∀ i ∈ s, o i+Q ≤ N) (g : Seq) (t : ℕ) :
    S (grid s o Q g) N t = ∑ b ∈ s ×ˢ s, S g Q (t-(o b.1+o b.2)) := by
  rw [← tri_self,tri,grid_eval ho,sum_product]
  apply sum_congr rfl
  intro i _
  simp_rw [grid_eval ho g (test t _),mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← tri_self,tri]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  have hx' := (mem_Icc.mp hx).1
  simp only [test,show o i+x+(o j+y) ≤ t ↔ x+y ≤ t-(o i+o j) by omega]

end TH
end

-- Diagonal alignment in one signal and bounded multiplicity in the other.
noncomputable section
namespace TH
open Finset
open scoped Classical

def body (m Q : ℕ) (c : Idx → ℕ) (g : Seq) :=
  grid (pairs m) (fun b => c b * Q) Q g

variable {m Q : ℕ} {c : Idx → ℕ} {g : Seq}

theorem room.fits (hc : room m c) (Q : ℕ) :
    ∀ i ∈ pairs m, c i*Q+Q ≤ zones m*Q := by
  intro i hi
  have ht' := (hc i hi).2
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right Q (by omega)

theorem mass_body (hc : room m c) (hb : mass g Q = 0) :
    mass (body m Q c g) (zones m*Q) = 0 := mass_grid (hc.fits Q) hb

theorem norm1_body (hc : room m c) (g : Seq) :
    norm1 (body m Q c g) (zones m*Q) ≤ (m:ℝ)^2 * norm1 g Q := by
  simpa only [body,pair_card,Nat.cast_pow] using norm1_grid (hc.fits Q) g

theorem body_live (hc : room m c) {x : ℕ} (hh : body m Q c g x ≠ 0) :
    (topTag m+1)*Q < x ∧ x ≤ (zones m-(topTag m+1))*Q := by
  obtain ⟨b,hb,hne⟩ := exists_ne_zero_of_sum_ne_zero hh
  have h : c b*Q < x ∧ x ≤ c b*Q+Q := by
    by_contra hn
    exact hne (by simp [slide,hn])
  obtain ⟨ha,hz⟩ := hc b hb
  refine ⟨lt_of_le_of_lt (Nat.mul_le_mul_right Q ha) h.1,h.2.trans ?_⟩
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right Q (by omega)

theorem body_small {C : ℝ} (hC : 0 ≤ C) (hg : ∀ i ∈ Icc 1 Q, |g i| ≤ C)
    (m : ℕ) (c : Idx → ℕ) (x : ℕ) :
    |body m Q c g x| ≤ (m:ℝ)^2 * C := by
  unfold body grid
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ pairs m, C := by
      apply sum_le_sum
      intro b _
      unfold slide
      split
      · apply hg _ (mem_Icc.mpr (by omega))
      · simpa using hC
    _ = _ := by rw [sum_const,nsmul_eq_mul,pair_card,Nat.cast_pow]

def pivot (m : ℕ) : ℕ := 2*(startL m + topTag m)
def focus (m Q : ℕ) := (pivot m + 1)*Q

theorem focus_le (hm : 6 ≤ m) (Q : ℕ) : focus m Q ≤ zones m*Q := by
  apply Nat.mul_le_mul_right
  have := zones_room hm
  unfold pivot startL
  omega

theorem S_focus (hm : 6 ≤ m) (hb : mass g Q = 0) (hg : 0 ≤ S g Q Q) :
    (m:ℝ)^2 * S g Q Q ≤ S (body m Q (forward m) g) (zones m*Q) (focus m Q) := by
  let A := (pairs m ×ˢ pairs m).filter fun b =>
    forward m b.1 + forward m b.2 = pivot m
  have hadd (u v : ℕ) : S g Q (focus m Q - (u*Q+v*Q)) =
      if u+v = pivot m then S g Q Q else 0 := by
    rw [← Nat.add_mul,focus]
    rcases lt_trichotomy (u+v) (pivot m) with h|h|h
    · rw [ite_eq_right h.ne]
      apply tri_full hb
      have hu := Nat.mul_le_mul_right Q (show u+v+2 ≤ pivot m+1 by omega)
      rw [Nat.add_mul (u+v)] at hu
      omega
    · rw [ite_eq_left h,h,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]
    · have hu := Nat.mul_le_mul_right Q (show pivot m+1 ≤ u+v by omega)
      rw [ite_eq_right h.ne',Nat.sub_eq_zero_of_le hu]
      simp [S]
  have hcnt : m^2 ≤ A.card := by
    let f : Idx → Idx × Idx := fun p => ((p.1,p.1),(p.2,p.2))
    have hf : Function.Injective f := fun _ _ he =>
      Prod.ext (congrArg (fun z => z.1.1) he) (congrArg (fun z => z.2.1) he)
    rw [← pair_card m, ← card_image_of_injective _ hf]
    apply card_le_card
    intro b h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hi₁,hi₂⟩ := pair_mem.mp hi
    have h₁ := tag_top hi₁
    have h₂ := tag_top hi₂
    refine mem_filter.mpr ⟨mem_product.mpr ⟨pair_mem.mpr ⟨hi₁,hi₁⟩,pair_mem.mpr ⟨hi₂,hi₂⟩⟩,?_⟩
    simp only [f,forward,pivot]
    omega
  have he : S (body m Q (forward m) g) (zones m*Q) (focus m Q) = ∑ _b ∈ A, S g Q Q := by
    rw [body, S_grid ((zone_bounds hm).1.fits Q)]
    unfold A
    rw [sum_filter]
    exact sum_congr rfl fun _ _ => hadd _ _
  rw [he,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hg
  exact_mod_cast hcnt

theorem S_back (hm : 6 ≤ m) (hq : 0 < Q) (hb : mass g Q = 0) (t : ℕ) :
    |S (body m Q (backward m) g) (zones m*Q) t| ≤ 512 * norm1 g Q ^ 2 := by
  let T := hits m (t/Q) ∪ hits m (t/Q-1)
  let R := fun b : Idx × Idx => t - (backward m b.1*Q + backward m b.2*Q)
  have ht : T.card ≤ 512 := (card_union_le _ _).trans
    (Nat.add_le_add (hits_bound _ _) (hits_bound _ _))
  have hh : T ⊆ pairs m ×ˢ pairs m :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [body,S_grid ((zone_bounds hm).2.fits Q)]
  have hsub : (∑ b ∈ pairs m ×ˢ pairs m, S g Q (R b)) = ∑ b ∈ T, S g Q (R b) := by
    symm
    apply sum_subset hh
    intro b hbh hn
    let k := backward m b.1+backward m b.2
    have hs : k ≠ t/Q ∧ k ≠ t/Q-1 := by
      simpa [T,hits,hbh,k] using hn
    unfold R
    rw [← Nat.add_mul]
    change S g Q (t-k*Q) = 0
    by_cases hl : t/Q < k
    · have hv := (Nat.div_lt_iff_lt_mul hq).mp hl
      rw [Nat.sub_eq_zero_of_le hv.le]
      simp [S]
    · have hv := (Nat.le_div_iff_mul_le hq).mp (show k+2 ≤ t/Q by omega)
      rw [Nat.add_mul] at hv
      exact tri_full hb (by omega)
  change |∑ b ∈ pairs m ×ˢ pairs m, S g Q (R b)| ≤ _
  rw [hsub]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _b ∈ T, norm1 g Q^2 := by
      apply sum_le_sum
      intro b _
      rw [← tri_self,sq]
      exact tri_bound _ _ _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)

end TH
end

noncomputable section
namespace TH
open Finset
open scoped Classical

def signal (m Q : ℕ) (c : Idx → ℕ) (g : Seq) : Seq :=
  rim m Q + body m Q c g

variable {m e : ℕ}

theorem cell_large (hm : 6 ≤ m) (he : 12*m ≤ e) : 4 ≤ cell m e := by
  unfold cell
  exact Nat.pow_le_pow_right (n:=2) (show 0 < 2 by decide) (show 2 ≤ 2*e-4*m by omega)

theorem product_cell (he : 12*m ≤ e) : zones m * cell m e = totalN e := by
  rw [zones,cell,totalN,← pow_add,show 4*m+(2*e-4*m)=2*e by omega]

theorem Zpos (e : ℕ) : 0 < Z e := by unfold Z; positivity

theorem Zsq (e : ℕ) : Z e ^ 2 = (totalN e:ℝ) := by
  rw [Z, ← pow_mul,totalN,Nat.cast_pow,Nat.cast_ofNat,mul_comm e 2]

theorem Nlog (e : ℕ) :
    (e:ℝ) ≤ Real.log (totalN e) ∧ Real.log (totalN e) ≤ 2*(e:ℝ) := by
  rw [totalN,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
  have hl := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hl' : 1/2 ≤ Real.log 2 := by linarith
  have hu' : Real.log 2 ≤ 1 := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) e)]
  · exact mul_le_of_le_one_right (by positivity) hu'

theorem m_sq_exp (m : ℕ) : (m:ℝ)^2 ≤ 2^(2*m) := by
  rw [mul_comm 2 m,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast m.lt_two_pow_self.le) _

theorem Zlarge (hm : 6 ≤ m) (he : 12*m ≤ e) : 8192 * (m:ℝ)^2 ≤ Z e := by
  calc
    _ ≤ 2^13 * (2:ℝ)^(2*m) := mul_le_mul (by norm_num) (m_sq_exp m) (by positivity) (by norm_num)
    _ ≤ _ := by
      rw [← pow_add,Z]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem Zsmall (he : 12*m ≤ e) : (m:ℝ)^2 * ((2:ℝ)^(9*m)/Z e) ≤ 1 := by
  rw [← mul_div_assoc,div_le_one (Zpos e)]
  apply le_trans (mul_le_mul_of_nonneg_right (m_sq_exp m) (by positivity))
  rw [← pow_add,Z]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem norm1_nonneg (g : Seq) (Q : ℕ) : 0 ≤ norm1 g Q :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem edge_error {c : Idx → ℕ} {g : Seq} (hm : 6 ≤ m) (he : 12*m ≤ e)
    (hc : room m c) (hg : norm1 g (cell m e) ≤ 4 * m * Z e) (t : ℕ) :
    |S (signal m (cell m e) c g) (totalN e) t -
     S (body m (cell m e) c g) (totalN e) t| ≤ (m:ℝ)^2 * Z e ^2 / 128 := by
  have hr := (rim_facts hm (cell_large hm he)).2.2.2.1
  have hb := (norm1_body hc g (Q:=cell m e)).trans (mul_le_mul_of_nonneg_left hg (by positivity))
  rw [← product_cell he]
  apply (tri_error _ _ _ _).trans
  have hz := Zpos e
  have hl := Zlarge hm he
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hx : 1 ≤ (m:ℝ)^2 * Z e := by
    have h2 : 1 ≤ (m:ℝ)^2 := one_le_pow₀ hm'
    exact one_le_mul_of_one_le_of_one_le h2 (by linarith)
  calc
    _ ≤ (4*(m:ℝ))^2 + 2*(4*m)*((m:ℝ)^2*(4*m*Z e)) := by
      have hr' := norm1_nonneg (rim m (cell m e)) (zones m*cell m e)
      have hb' := norm1_nonneg (body m (cell m e) c g) (zones m*cell m e)
      gcongr
    _ ≤ 48*(m:ℝ)^4*Z e := by
      linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg (m:ℝ))]
    _ ≤ _ := by
      have h₁ : 48*(m:ℝ)^2 ≤ Z e / 128 := by linarith [sq_nonneg (m:ℝ)]
      linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (m:ℝ)^2*Z e by positivity)]

end TH
end

noncomputable section
namespace TH
open Finset
open scoped Classical

variable {m e : ℕ} {g : Seq}

theorem large_P (hm : 6 ≤ m) (he : 12*m ≤ e) (hg : Seed m e g) :
    (m:ℝ)^3 * totalN e / 16 ≤ P (signal m (cell m e) (forward m) g) (totalN e) := by
  let Q := cell m e
  let t := focus m Q
  let a := signal m Q (forward m) g
  have ht : t ≤ totalN e := (focus_le hm Q).trans_eq (product_cell he)
  have ht' : t ∈ range (2*totalN e+1) := mem_range.mpr (by omega)
  apply le_trans _ (le_sup' (f:=fun r => |S a (totalN e) r|) ht')
  apply le_trans _ (le_abs_self _)
  have herr := (abs_le.mp (edge_error hm he (zone_bounds hm).1 hg.l1 t)).1
  have hpos : (0:ℝ) ≤ (m:ℝ) * Z e ^2 / 8 := by positivity
  have hx := (mul_le_mul_of_nonneg_left hg.big (sq_nonneg (m:ℝ))).trans
    (S_focus hm hg.bal (hpos.trans hg.big))
  rw [product_cell he] at hx
  have hb : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsq : 0 ≤ (m:ℝ)^2 * Z e ^2 := by positivity
  dsimp only [a,Q,t] at *
  rw [← Zsq]
  linarith only [hx,herr,hsq,mul_le_mul_of_nonneg_right hb hsq]

theorem small_P (hm : 6 ≤ m) (he : 12*m ≤ e) (hg : Seed m e g) :
    P (signal m (cell m e) (backward m) (rev (cell m e) g)) (totalN e) ≤
      8193 * (m:ℝ)^2 * totalN e := by
  have hq := cell_large hm he
  have hb := (mass_rev g _).trans hg.bal
  have hl := (norm1_rev g _).le.trans hg.l1
  apply sup'_le
  intro t _
  have herr := edge_error hm he (zone_bounds hm).2 hl t
  have hs := S_back hm (by omega : 0 < cell m e) hb t
  rw [product_cell he] at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm1_nonneg _ _) hl 2) (by norm_num))
  have hd := (abs_le.mp herr)
  have hp := abs_le.mp ht
  rw [← Zsq,abs_le]
  constructor <;> linarith only [hd.1,hd.2,hp.1,hp.2,show 0 ≤ (m:ℝ)^2 * Z e ^2 by positivity]

end TH
end

noncomputable section
namespace TH
open Finset
open scoped Classical

private theorem energy_log2 : 1/2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

private theorem energy_absorb {m e h : ℕ} (he : 12*m ≤ e) (hh : 1 ≤ h)
    (hn : h ≤ totalN e) :
    (m:ℝ)^2 * min (h:ℝ) (capW m e) ≤ 4*h*Real.log (2*(totalN e:ℝ)/h)^2 := by
  have hh' : (0:ℝ) < h := by exact_mod_cast Nat.lt_of_succ_le hh
  by_cases hsmall : h ≤ 2^(2*e-2*m)
  · have ha : 2^(2*m)*h ≤ 2*totalN e := by
      apply (Nat.mul_le_mul_left _ hsmall).trans
      rw [← pow_add,show 2*m+(2*e-2*m)=2*e by omega]
      unfold totalN
      omega
    have hb := Real.log_le_log (by positivity : (0:ℝ) < 2^(2*m))
      ((le_div_iff₀ hh').mpr (show (2:ℝ)^(2*m) * h ≤ 2*totalN e by exact_mod_cast ha))
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hb
    have hc : (m:ℝ) ≤ Real.log (2*(totalN e:ℝ)/h) := by
      apply le_trans _ hb
      nlinarith [energy_log2, (Nat.cast_nonneg (α:=ℝ) m)]
    rw [mul_right_comm (4:ℝ)]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hc 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (min_le_left _ _)
      (by positivity) (by positivity)
  · have ha : (m:ℝ)^2 * capW m e ≤ h := by
      have hx : m^2 * capW m e ≤ h := by
        apply le_trans _ (not_le.mp hsmall).le
        apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left m.lt_two_pow_self.le 2)).trans
        rw [capW,← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hx
    have hb : (2:ℝ) ≤ 2*(totalN e:ℝ)/h := by
      rw [le_div_iff₀ hh']
      exact_mod_cast Nat.mul_le_mul_left 2 hn
    have hc := energy_log2.trans (Real.log_le_log (by norm_num) hb)
    calc
      _ ≤ (m:ℝ)^2 * capW m e :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
      _ ≤ h := ha
      _ = 4*h*((1:ℝ)/2)^2 := by ring
      _ ≤ _ := by gcongr

private theorem energy_rim {a : Seq} {N m : ℕ} (ha : norm1 a N ≤ 4*m) (h : ℕ) :
    (∑ x ∈ Icc 1 (2*N), (D a N h x)^2) ≤ 32*N*(m:ℝ)^2 := by
  have hs (x : ℕ) : |D a N h x| ≤ 4*m := by
    apply le_trans _ ha
    unfold D norm1
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => abs_nonneg _))
    intro j hj
    rw [mem_Ioc] at hj
    rw [mem_Icc]
    omega
  calc
    _ ≤ ∑ _x ∈ Icc 1 (2*N), (4*(m:ℝ))^2 := by
      apply sum_le_sum
      intro x _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hs x) 2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_ofNat]
      ring

private theorem energy_sum (a b : Seq) (N h : ℕ) :
    (∑ x ∈ Icc 1 (2*N), (D (a+b) N h x)^2) ≤
      2 * ((∑ x ∈ Icc 1 (2*N), (D a N h x)^2) +
        (∑ x ∈ Icc 1 (2*N), (D b N h x)^2)) := by
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have he : D (a+b) N h x = D a N h x + D b N h x := by
    simp only [D,Pi.add_apply,sum_add_distrib]
  rw [he]
  nlinarith only [sq_nonneg (D a N h x - D b N h x)]

theorem energy_bound {m e : ℕ} {c : Idx → ℕ} {w : Idx → ℕ} {g : Seq}
    (hm : 6 ≤ m) (he : 12*m ≤ e) (hq : 4 ≤ cell m e)
    (hN : zones m * cell m e = totalN e) (hc : room m c)
    (hw : ∀ i ∈ pairs m, ((pairs m).filter fun j => c j = c i).card ≤ w i)
    (hs : (∑ i ∈ pairs m, (w i:ℝ)) ≤ 2*(m:ℝ)^2)
    (hb : mass g (cell m e) = 0)
    (hg : ∀ h : ℕ, 1 ≤ h → ∀ T : Finset ℕ,
      (∑ x ∈ T, (D g (cell m e) h x)^2) ≤ 96 * Z e ^2 * min (h:ℝ) (capW m e)) :
    Energy (rim m (cell m e) + body m (cell m e) c g) (totalN e) 100000 := by
  intro h hh hn
  have hl := (rim_facts hm hq).2.2.2.1
  rw [hN] at hl
  have hr := energy_rim hl h
  have ho := hc.fits (cell m e)
  rw [hN] at ho
  have hg' := grid_energy ho hw hb (hg h hh)
  have hz : Z e ^ 2 = (totalN e:ℝ) := by
    rw [Z, totalN, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm e]
  rw [hz] at hg'
  let u := min (h:ℝ) (capW m e)
  have hu : 1 ≤ u := by
    refine le_min (by exact_mod_cast hh) ?_
    exact_mod_cast (Nat.one_le_pow (2*e-8*m) 2 (by decide))
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have hr' := hr.trans (le_mul_of_one_le_right (by positivity) hu)
  have hg'' := hg'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
      (show (0:ℝ) ≤ 96 * (totalN e:ℝ) * u by positivity))
  refine (energy_sum _ _ _ _).trans ?_
  calc
    _ ≤ 2*(32*(totalN e:ℝ)*m^2*u + 4*(2*(m:ℝ)^2)*(96*(totalN e:ℝ)*u)) :=
      mul_le_mul_of_nonneg_left (add_le_add hr' hg'') (by norm_num)
    _ = 1600*(totalN e:ℝ)*((m:ℝ)^2*u) := by ring
    _ ≤ 1600*(totalN e:ℝ)*(4*h*Real.log (2*(totalN e:ℝ)/h)^2) :=
      mul_le_mul_of_nonneg_left (energy_absorb he hh hn) (by positivity)
    _ = 6400*h*(totalN e:ℝ)*Real.log (2*(totalN e:ℝ)/h)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

end TH
end

-- Assemble two signals with identical autocorrelations and different peak orders.
noncomputable section
namespace TH
open Finset
open scoped Classical

variable {m e : ℕ}

theorem signal_good {c : Idx → ℕ} {g : Seq} (hm : 6 ≤ m) (he : 12*m ≤ e)
    (hc : room m c) (hb : mass g (cell m e) = 0)
    (hs : ∀ x ∈ Icc 1 (cell m e), |g x| ≤ (2:ℝ)^(9*m)/Z e)
    (hE : Energy (signal m (cell m e) c g) (totalN e) 100000) :
    Good (signal m (cell m e) c g) (totalN e) 100000 ∧
    signal m (cell m e) c g 1 = 1 ∧ signal m (cell m e) c g (totalN e) = 1 := by
  have hq := cell_large hm he
  obtain ⟨hr1,hr2,hr0,_,hrb,hrz⟩ := rim_facts hm hq
  have h0 := mass_body hc hb
  have hN := product_cell he
  unfold mass at h0 hr0
  rw [hN] at h0 hr0 hr2
  have h1 : body m (cell m e) c g 1 = 0 := by
    by_contra hn
    have hl := (body_live hc hn).1
    rw [Nat.add_mul,one_mul] at hl
    omega
  have h2 : body m (cell m e) c g (totalN e) = 0 := by
    by_contra hn
    have hl := (body_live hc hn).2
    have hz := zones_room hm
    have hlt := Nat.mul_lt_mul_of_pos_right
      (by omega : zones m-(topTag m+1) < zones m) (by omega : 0 < cell m e)
    omega
  unfold signal
  refine ⟨⟨hE,?_,?_⟩, by rw [Pi.add_apply,hr1,h1,add_zero], by rw [Pi.add_apply,hr2,h2,add_zero]⟩
  · intro i _
    rw [Pi.add_apply]
    by_cases hi : body m (cell m e) c g i = 0
    · rw [hi,add_zero]
      exact hrb _
    have hl := body_live hc hi
    rw [hrz i hl.1 hl.2,zero_add]
    have := Zpos e
    exact (body_small (by positivity) hs _ _ _).trans (Zsmall he)
  · simp only [Pi.add_apply,sum_add_distrib,h0,hr0,add_zero]

theorem pair_exists (hm : 6 ≤ m) (he : 12*m ≤ e) :
    ∃ a b : Seq, Good a (totalN e) 100000 ∧ Good b (totalN e) 100000 ∧
    a 1 = 1 ∧ a (totalN e) = 1 ∧ b 1 = 1 ∧ b (totalN e) = 1 ∧
    (∀ k, C a (totalN e) k = C b (totalN e) k) ∧
    (∀ i, |a i-b i| ≤ 2*(m:ℝ)^2*((2:ℝ)^(9*m) / Z e)) ∧
    (m:ℝ)^3 * totalN e / 16 ≤ P a (totalN e) ∧
    P b (totalN e) ≤ 8193*(m:ℝ)^2 * totalN e := by
  obtain ⟨g,hg⟩ := seed_exists hm he
  have hq := cell_large hm he
  have hN := product_cell he
  obtain ⟨hc,hd⟩ := zone_bounds hm
  have hr := (mass_rev g _).trans hg.bal
  have hr' : ∀ x ∈ Icc 1 (cell m e), |rev (cell m e) g x| ≤ (2:ℝ)^(9*m)/Z e := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    exact hg.small _ (mem_Icc.mpr (by omega))
  have hE := energy_bound hm he hq hN hc repeats_ok (repeats_sum m).le hg.bal hg.en
  have hE' := energy_bound (w:=fun _ => 2) hm he hq hN hd back_repeats
    (by rw [sum_const,nsmul_eq_mul,pair_card,Nat.cast_pow,Nat.cast_ofNat,mul_comm])
    hr (fun h hh T => rev_energy (hg.en h hh) T)
  obtain ⟨ha,ha1,ha2⟩ := signal_good hm he hc hg.bal hg.small hE
  obtain ⟨hb,hb1,hb2⟩ := signal_good hm he hd hr hr' hE'
  refine ⟨_,_,ha,hb,ha1,ha2,hb1,hb2,?_,?_,large_P hm he hg,small_P hm he hg⟩
  · intro k
    rw [← hN]
    exact same_C hm hq g k
  · intro i
    have := Zpos e
    have hn : 0 ≤ (2:ℝ)^(9*m)/Z e := by positivity
    simp only [signal,Pi.add_apply,add_sub_add_left_eq_sub]
    exact (abs_sub _ _).trans ((add_le_add (body_small hn hg.small _ _ _)
      (body_small hn hr' _ _ _)).trans_eq (by ring))

end TH
end

-- Choose a dilation depending only on delta. It absorbs all cell amplitudes while preserving the cubic logarithm.
noncomputable section
namespace TH
open Finset
open scoped Classical

theorem entry_bound {m e J : ℕ} {δ : ℝ} (hm : 1 ≤ m) (he : e = J*m)
    (hJ : 6 ≤ (J:ℝ)*δ) :
    2*(m:ℝ)^2*((2:ℝ)^(9*m) / Z e) ≤ (totalN e:ℝ)^(δ-1/2) := by
  have hz := Zpos e
  calc
    _ ≤ (2:ℝ)^(12*m) / Z e := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hz.le
      apply le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (m_sq_exp m) (show (0:ℝ) ≤ 2 by norm_num))
        (show 0 ≤ (2:ℝ)^(9*m) by positivity))
      rw [mul_assoc, ← pow_add, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (2:ℝ)^(((12*m:ℕ):ℝ) - (e:ℝ)) := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_natCast,Z]
    _ ≤ _ := by
      rw [totalN,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [he]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg (α:=ℝ) m)]

theorem peak_difference {m J e : ℕ} (hm : 262176 ≤ m) (hJ : 12 ≤ J)
    (he : e = J*m) {x y : ℝ} (hx : (m:ℝ)^3 * totalN e / 16 ≤ x)
    (hy : y ≤ 8193*(m:ℝ)^2 * totalN e) :
    1/(32*(2*(J:ℝ))^3)*(totalN e:ℝ)*Real.log (totalN e)^3 ≤ |x-y| := by
  have hm' : (262176:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hj : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have hl : Real.log (totalN e) ≤ 2*(J:ℝ)*m := by
    apply (Nlog e).2.trans
    rw [he,Nat.cast_mul,mul_assoc]
  have hp := (Nat.cast_nonneg (α:=ℝ) e).trans (Nlog e).1
  calc
    _ ≤ 1/(32*(2*(J:ℝ))^3)*(totalN e:ℝ)*(2*(J:ℝ)*m)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hl 3) (by positivity)
    _ = (m:ℝ)^3 * totalN e / 32 := by field_simp
    _ ≤ x-y := by
      linarith [mul_le_mul_of_nonneg_right hm'
        (show 0 ≤ (m:ℝ)^2 * totalN e by positivity)]
    _ ≤ |x-y| := le_abs_self _

theorem near_separation :
    ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
    ∀ X : ℕ, ∃ N ≥ max 16 X, ∃ a b : Seq, Good a N B ∧ Good b N B ∧
      a 1 = 1 ∧ a N = 1 ∧ b 1 = 1 ∧ b N = 1 ∧ (∀ k < N, C a N k = C b N k) ∧
      (∀ i ∈ Icc 1 N, |a i-b i| ≤ (N:ℝ)^(δ-1/2)) ∧
      c*N*Real.log N^3 ≤ |P a N-P b N| := by
  intro δ hd _
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 12 (6/δ))
  obtain ⟨hj,hj'⟩ := max_lt_iff.mp hJ
  have hjn : 12 ≤ J := by exact_mod_cast hj.le
  have hjd : 6 ≤ (J:ℝ)*δ := (div_lt_iff₀ hd).mp hj' |>.le
  have hjp : 0 < (J:ℝ) := by linarith
  refine ⟨100000,1/(32*(2*(J:ℝ))^3),by norm_num,by positivity,?_⟩
  intro X
  obtain ⟨m,hm⟩ : ∃ m : ℕ, max 262176 X ≤ m := ⟨_,le_rfl⟩
  obtain ⟨e,he⟩ : ∃ e : ℕ, e = J*m := ⟨_,rfl⟩
  have he' : 12*m ≤ e := by rw [he]; exact Nat.mul_le_mul_right _ hjn
  have hx : 2*e < totalN e := Nat.lt_two_pow_self
  obtain ⟨a,b,ha,hb,h1,h2,h3,h4,hc,hdiff,hl,hu⟩ := pair_exists (by omega) he'
  refine ⟨totalN e,by omega,a,b,ha,hb,h1,h2,h3,h4,fun k _ => hc k,?_,?_⟩
  · intro i _
    exact (hdiff i).trans (entry_bound (by omega) he hjd)
  · exact peak_difference (by omega) hjn he hl hu

end TH
end

theorem Conjectures.TriangleLogSaving.Wma3 : (open scoped Classical in
let S := fun (a : ℕ → ℝ) (N t : ℕ) =>
  ∑ i ∈ Finset.Icc 1 (min N t), a i * ∑ j ∈ Finset.Icc 1 (min N (t-i)), a j
let P := fun (a : ℕ → ℝ) (N : ℕ) =>
  (Finset.range (2*N+1)).sup' (by simp) (fun t => |S a N t|)
let C := fun (a : ℕ → ℝ) (N k : ℕ) => ∑ i ∈ Finset.Icc 1 (N-k), a i*a (i+k)
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
∀ X : ℕ, ∃ N ≥ max 16 X, ∃ a b : ℕ → ℝ, Good a N B ∧ Good b N B ∧
 a 1 = 1 ∧ a N = 1 ∧ b 1 = 1 ∧ b N = 1 ∧ (∀ k < N, C a N k = C b N k) ∧
 (∀ i ∈ Finset.Icc 1 N, |a i-b i| ≤ (N:ℝ)^(δ-1/2)) ∧
 c*N*Real.log N^3 ≤ |P a N-P b N|) := by
  exact TH.near_separation
