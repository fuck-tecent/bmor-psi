import Mathlib

noncomputable section
namespace T340
open Finset
variable {V : Type} {A : V → V → Prop} {u v w : V} {m n : ℕ}
def path (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))

lemma nil (A : V → V → Prop) (v : V) : path A 0 v v :=
  ⟨fun _ => v,rfl,rfl,by intro i h; omega⟩

lemma snoc (p : path A m u v) (e : A v w) : path A (m+1) u w := by
  obtain ⟨f,hf,he,hs⟩ := p
  refine ⟨fun i => if i ≤ m then f i else w,?_,?_,?_⟩
  · simpa using hf
  · simp
  · intro i hi
    by_cases h : i = m
    · subst i
      simpa [he] using e
    · simpa [show i ≤ m by omega,show i+1 ≤ m by omega] using hs i (by omega)

lemma proper {V : Type} [Fintype V] [DecidableEq V] (k : ℕ) (N : V → Finset V)
    (atom : ∀ z : V → ℚ, (∀ i, 0 ≤ z i) → 0 < ∑ i, z i →
      (∀ i, 0 < z i → 0 < (k : ℚ) * (∑ j ∈ N i, z j) - ∑ j, z j) → ∀ i, 0 < z i)
    (x : V → ℚ) (hx : ∀ i, 0 < x i)
    (S : Finset V) (ne : S.Nonempty) (p : V) (hp : p ∉ S) :
    ∃ i ∈ S, (k : ℚ) * (∑ j ∈ S ∩ N i, x j) ≤ ∑ j ∈ S, x j := by
  by_contra! bad
  let z := fun i => if i ∈ S then x i else 0
  have hz (i) : 0 ≤ z i := by
    unfold z
    split
    · exact (hx i).le
    · exact le_rfl
  have zz : ∑ i, z i = ∑ i ∈ S, x i := by
    unfold z
    rw [← sum_filter]
    simp
  have pos : 0 < ∑ i, z i := zz.symm ▸ sum_pos (fun i _ => hx i) ne
  have atp := atom z hz pos (by
    intro i hi
    have is : i ∈ S := by
      by_contra nh
      simp [z,nh] at hi
    have hit : ∑ j ∈ N i, z j = ∑ j ∈ S ∩ N i, x j := by
      have eq : (N i).filter (fun j => j ∈ S) = S ∩ N i := by
        ext j
        simp only [mem_filter, mem_inter, and_comm]
      unfold z
      rw [← sum_filter,eq]
    rw [zz,hit]
    exact sub_pos.mpr (bad i is)) p
  simp [z,hp] at atp

lemma bound : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Shell : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => Lapse A v w m)
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    (2 ≤ k → ∀ A x, Avoid A → Atomic A → Flat A x → ∀ u m, 0 < m → m < k → ∃ v ∈ Shell A u m, Tot x + 1 - Mass x (Ball A u m) ≤ (k : ℚ) * Mass x (Ball A u (m+1) \ Ball A u m) ∧ Mass x (Ball A u m ∩ Out A v) * k ≤ Mass x (Ball A u m))
) := by
  classical
  intro k V inst ne Rel Out Walk Avoid Lapse Within Vec Mass Tot Hit Act Atomic Flat Shell Ball
    hk A x ha atom flat u m hm mk
  obtain ⟨hx,he⟩ := flat
  have mono (S T : Finset V) (h : S ⊆ T) : Mass x S ≤ Mass x T :=
    sum_le_sum_of_subset_of_nonneg h fun i _ _ => (hx i).le
  have tot : 0 < Tot x := sum_pos (fun i _ => hx i) univ_nonempty
  have eq (v) : (k : ℚ) * Mass x (Out A v) = Tot x + 1 := by
    have h : (k : ℚ) * Mass x (Out A v) - Tot x = 1 := he v
    linarith
  have out : (Out A u).Nonempty := by
    by_contra h
    have e := eq u
    rw [not_nonempty_iff_eq_empty.mp h] at e
    have z : Mass x ∅ = 0 := sum_empty
    rw [z] at e
    linarith
  let S := Ball A u m
  have step (n : ℕ) (lt : n < k) (v y : V) (p : path A n u v) (edge : A v y) :
      y ≠ u ∧ path A (n+1) u y := by
    have t : path A (n+1) u y := snoc p edge
    refine ⟨?_,t⟩
    intro e
    rw [e] at t
    exact ha u (n+1) (by omega) lt t
  have ns : S.Nonempty := by
    obtain ⟨y,hy⟩ := out
    obtain ⟨ny,py⟩ := step 0 (by omega) u y (nil A u) (mem_filter.mp hy).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,ny,1,hm,py⟩⟩
  have miss : u ∉ S := fun h => (mem_filter.mp h).2.1 rfl
  obtain ⟨v,hv,low⟩ := proper k (Out A) atom x hx S ns u miss
  change (k : ℚ) * Mass x (S ∩ Out A v) ≤ Mass x S at low
  have ub : Mass x S ≤ Tot x := mono S univ (subset_univ _)
  have no (l : ℕ) (lt : l < m) (p : Walk A l u v) : False := by
    have sub : Out A v ⊆ S := by
      intro y hy
      obtain ⟨ny,py⟩ := step l (by omega) v y p (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _,ny,l+1,lt,py⟩
    rw [inter_eq_right.mpr sub, eq] at low
    linarith
  obtain ⟨l,le,p⟩ := (mem_filter.mp hv).2.2
  have hvm : Walk A m u v := (show l = m by
    exact le_antisymm le (le_of_not_gt (fun lt => no l lt p))) ▸ p
  refine ⟨v,mem_filter.mpr ⟨mem_univ _, hvm,no⟩,?_,?_⟩
  · have sub : Out A v \ (S ∩ Out A v) ⊆ Ball A u (m+1) \ S := by
      intro y hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      obtain ⟨ny,py⟩ := step m mk v y hvm (mem_filter.mp a).2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ny,m+1,le_rfl,py⟩,
        fun h => b (mem_inter.mpr ⟨h,a⟩)⟩
    have part : Mass x (Out A v \ (S ∩ Out A v)) + Mass x (S ∩ Out A v) = Mass x (Out A v) :=
      sum_sdiff (show S ∩ Out A v ⊆ Out A v from inter_subset_right)
    have hmul := mul_le_mul_of_nonneg_left (mono _ _ sub) (Nat.cast_nonneg (α := ℚ) k)
    have balance := eq v
    rw [← part,mul_add] at balance
    change Tot x + 1 - Mass x S ≤ (k : ℚ) * Mass x (Ball A u (m+1) \ S)
    linarith
  · rw [mul_comm]
    exact low

end T340
end

theorem Conjectures.CaccettaHaggkvist.FrontierExpansion : (
by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Atomic : Rel → Prop := fun A => ∀ z : Vec, (∀ i, 0 ≤ z i) → 0 < Tot z → (∀ i, 0 < z i → 0 < Act A z i) → ∀ i, 0 < z i
    let Flat : Rel → Vec → Prop := fun A x => (∀ i, 0 < x i) ∧ ∀ i, Act A x i = 1
    let Shell : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => Lapse A v w m)
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    (2 ≤ k → ∀ A x, Avoid A → Atomic A → Flat A x → ∀ u m, 0 < m → m < k → ∃ v ∈ Shell A u m, Tot x + 1 - Mass x (Ball A u m) ≤ (k : ℚ) * Mass x (Ball A u (m+1) \ Ball A u m) ∧ Mass x (Ball A u m ∩ Out A v) * k ≤ Mass x (Ball A u m))
) := by
  classical
  exact T340.bound
