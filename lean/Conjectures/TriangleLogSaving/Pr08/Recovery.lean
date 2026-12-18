import Conjectures.TriangleLogSaving.Pr08.Core

namespace BuyiPr08

/- PrimeMatrix.Pr8Split -/
/-! Splitting independent coordinates and identifying the last coordinates with play. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {α : Type} [Fintype α] [Nonempty α] {k : ℕ}

def fits (C : Fin k → α → Vec k) (b : Vec k) (T : Finset (Fin k)) (y : Fin k → α) :
    Set (Dual F (Vec k)) := {l | ∀ j ∈ T, l (C j (y j)) = b j}

def completeAt (C : Fin k → α → Vec k) (b : Vec k) (R : Finset (Fin k))
    (U : Set (Dual F (Vec k))) :=
  mu (fun y => ind (∃ l ∈ U, l ∈ fits C b R y))

theorem split_coords (T : Finset (Fin k)) (f : (Fin k → α) → ℝ) :
    mu f = mu (fun y : Fin k → α => mu (fun z : Fin k → α => f (fun i => if i ∈ T then y i else z i))) := by
  let u : ((Fin k → α) × (Fin k → α)) → ((Fin k → α) × (Fin k → α)) :=
    fun p => (fun i => if i ∈ T then p.1 i else p.2 i, fun i => if i ∈ T then p.2 i else p.1 i)
  have hu : Function.Involutive u := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ T <;> simp [u,h]
  have h := mu_equiv (Function.Involutive.toPerm u hu) (fun z => f z.1)
  rw [mu_pair,mu_pair] at h
  simp only [mu_const] at h
  exact h.symm

theorem split_fits (C : Fin k → α → Vec k) (b : Vec k) (T : Finset (Fin k)) :
    mu (fun y => ind (fits C b univ y).Nonempty) =
    mu (fun y => completeAt C b (univ \ T) (fits C b T y)) := by
  rw [split_coords T]
  apply mu_congr
  intro y
  apply mu_congr
  intro z
  apply congrArg ind
  apply propext
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l,fun i hi => ?_,fun i hi => ?_⟩
    · simpa [hi] using hl i (mem_univ i)
    · simpa [(mem_sdiff.mp hi).2] using hl i (mem_univ i)
  · rintro ⟨l,hl,hr⟩
    refine ⟨l,fun i hi => ?_⟩
    by_cases h : i ∈ T
    · simpa [h] using hl i h
    · simpa [h] using hr i (mem_sdiff.mpr ⟨hi,h⟩)

theorem one_more (C : Fin k → α → Vec k) (b : Vec k)
    {R : Finset (Fin k)} {j : Fin k} (hj : j ∉ R) (U : Set (Dual F (Vec k))) :
    completeAt C b (insert j R) U =
    mu (fun a => completeAt C b R (requireAt U (C j a) (b j))) := by
  unfold completeAt
  rw [refresh j,mu_swap]
  apply mu_congr
  intro a
  apply mu_congr
  intro y
  apply congrArg ind
  apply propext
  constructor
  · rintro ⟨l,hl,h⟩
    refine ⟨l,⟨hl,by simpa using h j (mem_insert_self _ _)⟩,fun i hi => ?_⟩
    have he : i ≠ j := fun e => hj (e ▸ hi)
    simpa [he] using h i (mem_insert_of_mem hi)
  · rintro ⟨l,⟨hl,hl'⟩,h⟩
    refine ⟨l,hl,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · simpa using hl'
    · have he : i ≠ j := fun e => hj (e ▸ hi)
      simpa [he] using h i hi

omit [Nonempty α] in
theorem play_indices (C : Fin k → α → Vec k) (b : Vec k) {j : ℕ} {e f : ℕ → Fin k}
    (h : ∀ i ≤ j, e i = f i) (S : Submodule F (Vec k)) (U : Set (Dual F (Vec k))) :
    play univ (C ∘ e) (b ∘ e) (fun _ => 1) j S U =
    play univ (C ∘ f) (b ∘ f) (fun _ => 1) j S U := by
  induction j generalizing S U with
  | zero => rfl
  | succ j ih =>
    rw [play,play]
    simp only [Function.comp_apply,h _ le_rfl]
    exact mu_congr fun _ => ih (fun _ hi => h _ (hi.trans (Nat.le_succ j))) _ _

theorem as_play (hk : 1 ≤ k) (C : Fin k → α → Vec k) (b : Vec k) (R : Finset (Fin k)) :
    ∃ e : ℕ → Fin k, ∀ S U, completeAt C b R U =
      play univ (C ∘ e) (b ∘ e) (fun _ => 1) R.card S U := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨0,hk⟩,fun S U => ?_⟩
    simp [completeAt,fits,ind,play,Set.Nonempty,mu_const]
    rfl
  | @insert j R hj ih =>
    obtain ⟨e,he⟩ := ih
    let f := Function.update e (R.card+1) j
    refine ⟨f,fun S U => ?_⟩
    rw [card_insert_of_notMem hj,one_more C b hj,play]
    simp only [Function.comp_apply,show f (R.card+1) = j by simp [f]]
    apply mu_congr
    intro a
    rw [he (grow S (C j a))]
    exact play_indices C b (fun i hi => by simp [f,show i ≠ R.card+1 by omega]) _ _

end
end Subtable


/- PrimeMatrix.Pr8Window -/
/-! The observed initial segment determines the affine extension problem exactly. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {k L : ℕ} {A : Table} {Q P : Finset ℕ} {T : Finset (Fin k)}
  {D : Fin k → Vec k} {x : Tuple k Q} {y : Tuple k P}

def feed (P : Finset ℕ) (A : Table) (D : Fin k → Vec k) (x : Tuple k Q)
    (j : Fin k) (a : ↥P) := stream A x a + D j

theorem independent (h : ¬fails A D T x y) :
    LinearIndependent F (fun j : ↥T => column A D x y j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f he i
  rcases binary (f i) with hi|hi
  · exact hi
  exfalso
  let U := univ.filter (fun j : ↥T => f j = 1)
  refine h ⟨U.image Subtype.val,mem_powerset.mpr ?_,?_,?_⟩
  · intro j hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact a.property
  · exact (show U.Nonempty from ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).image _
  · rw [relates,sum_image Subtype.val_injective.injOn]
    unfold U
    rw [sum_filter]
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro j _
    rcases binary (f j) with hj|hj <;> simp [hj]

theorem init_state {b : Vec k} (ht : T.card + L = k) (hb : ∃ j ∈ T, b j = 1)
    (h : ¬fails A D T x y) :
    ∃ (S : Submodule F (Vec k)) (g : S →ₗ[F] F),
      fits (feed P A D x) b T y = lifts g ∧ g.range = ⊤ ∧ cod S = L := by
  let v := fun j : ↥T => column A D x y j
  let S := Submodule.span F (Set.range v)
  have hi : LinearIndependent F v := independent h
  let B : Basis (↥T) F S := Basis.span hi
  let g : S →ₗ[F] F := B.constr F (fun j => b j)
  have he (j : ↥T) : g (B j) = b j := B.constr_basis F (fun j => b j) j
  refine ⟨S,g,?_,?_,?_⟩
  · ext l
    constructor
    · intro hl
      apply B.ext
      intro j
      rw [he]
      rw [LinearMap.comp_apply,show B j = _ from Basis.span_apply hi j]
      exact hl j j.property
    · intro hl j hj
      have hu := (LinearMap.congr_fun hl (B ⟨j,hj⟩)).trans (he ⟨j,hj⟩)
      rw [LinearMap.comp_apply,show B ⟨j,hj⟩ = _ from Basis.span_apply hi ⟨j,hj⟩] at hu
      exact hu
  · obtain ⟨j,hj,hb'⟩ := hb
    apply LinearMap.range_eq_top.mpr
    intro a
    exact ⟨a • B ⟨j,hj⟩,by rw [map_smul,he];simp [hb']⟩
  · have hc : finrank F S = T.card := (finrank_span_eq_card hi).trans (Fintype.card_coe _)
    rw [cod,hc,finrank_pi,Fintype.card_fin]
    omega

theorem play_close [Nonempty ↥P] (ha : signs A Q P) (hk : 1 ≤ k)
    {b : Vec k} (ht : T.card + L = k) (hb : ∃ j ∈ T, b j = 1)
    (x : Tuple k Q) (y : Tuple k P) (D : Fin k → Vec k) :
    |completeAt (feed P A D x) b (univ \ T) (fits (feed P A D x) b T y) - w L L| ≤
    2 * L * error P A x + ind (fails A D T x y) := by
  have hc := err_nn (A:=A) (P:=P) x
  by_cases h : fails A D T x y
  · rw [ind_yes h]
    have hf : 0 ≤ completeAt (feed P A D x) b (univ \ T) (fits (feed P A D x) b T y) :=
      mu_nn fun _ => ind_nn _
    have hg : completeAt (feed P A D x) b (univ \ T) (fits (feed P A D x) b T y) ≤ 1 :=
      mu_le fun _ => ind_le _
    have hn : 0 ≤ 2 * L * error P A x := by positivity
    rw [abs_le]; constructor <;> linarith [(w_bounds L L).1,(w_bounds L L).2]
  obtain ⟨S,g,he,hg,hd⟩ := init_state ht hb h
  obtain ⟨e,hrep⟩ := as_play hk (feed P A D x) b (univ \ T)
  have hl : (univ \ T).card = L := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
  rw [ind_no h,add_zero,he,hrep S,hl]
  let R := fun _ : ℕ => (⊤ : Submodule F F)
  have hsched : schedule R (b ∘ e) = fun _ => 1/2 := by
    funext i
    simp [schedule,R,power]
  have hw := joint_comparison univ_nonempty hc (feed P A D x ∘ e) (b ∘ e) R
    (φ:=fun _ => 1) (by intro i; norm_num) (j:=L)
    (fun i _ => bias_translate (walsh ha x) (D (e (i+1))))
    (fun i _ => by simp [R,grow]) g hg
  rw [hsched,special,hd] at hw
  exact hw

end
end Subtable


/- PrimeMatrix.Pr8IID -/
/-! An explicit comparison for iid row and column indices on an arbitrary sign table. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {k L : ℕ} {Q P : Finset ℕ} {A : Table}

def wins (A : Table) (D : Fin k → Vec k) (b : Vec k) (x : Tuple k Q) (y : Tuple k P) :=
  (fits (feed P A D x) b univ y).Nonempty
def iid (Q P : Finset ℕ) (A : Table) (D : Fin k → Vec k) (b : Vec k) :=
  mu (fun x : Tuple k Q => mu (fun y : Tuple k P => ind (wins A D b x y)))

theorem iid_bound [Nonempty ↥Q] [Nonempty ↥P] (ha : signs A Q P)
    (hL : L < k) (D : Fin k → Vec k) {b : Vec k} (hb : ∃ j, b j = 1) :
    |iid Q P A D b - refRate k| ≤
      (256 + 2*L)*cost Q P A k + 256*cost P Q (tr A) k +
      (2*power L + power k + (5/6:ℝ)^k) := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨T,ht,_,hc⟩ := exists_subsuperset_card_eq (subset_univ {j})
    (by rw [card_singleton]; omega : ({j} : Finset (Fin k)).card ≤ k-L)
    (by simp : k-L ≤ (univ : Finset (Fin k)).card)
  have hT : T.card+L = k := by omega
  have hu : ∃ i ∈ T, b i = 1 := ⟨j,ht (mem_singleton_self j),hj⟩
  have hk : 1 ≤ k := by omega
  have h (x : Tuple k Q) :
      |mu (fun y : Tuple k P => ind (wins A D b x y)) - w L L| ≤
      2*L*error P A x + mu (fun y : Tuple k P => ind (fails A D T x y)) := by
    unfold wins
    rw [split_fits _ _ T]
    have hs := mu_abs fun y : Tuple k P => play_close ha hk hT hu x y D
    rw [mu_add,mu_const] at hs
    exact hs
  have hx := mu_abs h
  rw [mu_add,mu_mul] at hx
  change |iid Q P A D b - w L L| ≤ 2*L*cost Q P A k + _ at hx
  have hp := prefix_bound ha D T hT
  have hz := abs_sub_le (iid Q P A D b) (w L L) (refRate k)
  have hn := abs_sub_le (w L L) (w k k) (refRate k)
  have hv := w_close hL.le
  rw [abs_sub_comm] at hv
  linarith [label_error hk]

end
end Subtable


/- PrimeMatrix.Pr8Sample -/
/-! Sampling costs and the exact fibres of the map from ordered tuples to subsets. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix.Community.Walk
open scoped Classical
variable {Q P : Finset ℕ} {A : Table} {k : ℕ}
def injSet (Q : Finset ℕ) (k : ℕ) : Finset (Tuple k Q) := univ.filter Function.Injective
def loss (k m : ℕ) := 2*(k:ℝ)^2/m

theorem inj_card (Q : Finset ℕ) (k : ℕ) : (injSet Q k).card = Q.card.descFactorial k := by
  let e : ↥(injSet Q k) ≃ (Fin k ↪ ↥Q) :=
    { toFun := fun x => ⟨x.val,(mem_filter.mp x.property).2⟩
      invFun := fun f => ⟨f,mem_filter.mpr ⟨mem_univ _,f.injective⟩⟩
      left_inv := by intro; rfl
      right_inv := by intro; rfl }
  simpa only [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_fin] using Fintype.card_congr e

theorem keys_of_inj {x : Tuple k Q} (hx : x ∈ injSet Q k) : keys x ∈ Q.powersetCard k := by
  have he := (mem_filter.mp hx).2
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (x i).property
  · rw [keys,card_image_of_injective _ (show Function.Injective (fun i => (x i).val) from Subtype.val_injective.comp he),card_univ,Fintype.card_fin]

theorem fibre_card {K : Finset ℕ} (hK : K ∈ Q.powersetCard k) :
    ((injSet Q k).filter fun x => keys x = K).card ≤ k.factorial := by
  let U := (injSet Q k).filter fun x => keys x = K
  have hv (x : ↥U) (i : Fin k) : (x.val i).val ∈ K := by
    rw [← (mem_filter.mp x.property).2]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let a (x : ↥U) : Fin k ↪ ↥K :=
    ⟨fun i => ⟨(x.val i).val,hv x i⟩, fun _ _ he =>
      (mem_filter.mp (mem_filter.mp x.property).1).2
        (Subtype.ext (congrArg (fun z : ↥K => z.val) he))⟩
  have ha : Function.Injective a := by
    intro x y h
    exact Subtype.ext (funext fun i => Subtype.ext
      (congrArg (fun t : Fin k ↪ ↥K => (t i).val) h))
  have ht := Fintype.card_le_of_injective a ha
  rw [Fintype.card_coe,Fintype.card_embedding_eq,Fintype.card_coe,
    Fintype.card_fin,(mem_powersetCard.mp hK).2,Nat.descFactorial_self] at ht
  exact ht

theorem loss_le {m N : ℕ} (hm : 0 < m) (hN : m ≤ N+1) (h : N ≤ m) (k : ℕ) :
    1 - (N.descFactorial k:ℝ) / (m:ℝ)^k ≤ loss k m := by
  have hmp : 0 < (m:ℝ) := by positivity
  have hv : (m:ℝ) * ((m:ℝ)^k - N.descFactorial k) ≤ 2*(k:ℝ)^2*m^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hl : (m:ℝ) - ((N-k:ℕ):ℝ) ≤ k + 1 := by
        have : (m:ℝ) ≤ ((N-k:ℕ):ℝ) + ((k:ℝ)+1) := by exact_mod_cast (show m ≤ N-k+(k+1) by omega)
        linarith
      have hd : (N.descFactorial k:ℝ) ≤ (m:ℝ)^k := by
        exact_mod_cast (Nat.descFactorial_le_pow N k).trans (Nat.pow_le_pow_left h k)
      have he := mul_le_mul_of_nonneg_left (mul_le_mul hl hd (by positivity) (by positivity)) hmp.le
      have hi := mul_le_mul_of_nonneg_left ih hmp.le
      have hj : 0 ≤ (3*(k:ℝ)+1)*m^k*(m:ℝ) := by positivity
      rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      linarith
  rw [loss]
  field_simp
  linarith

theorem inj_sum (A : Table) (P Q : Finset ℕ) (k : ℕ) :
    ∑ x ∈ injSet Q k, peak P A (keys x) ≤
      (k.factorial:ℝ) * ∑ K ∈ Q.powersetCard k, peak P A K := by
  rw [← sum_fiberwise_of_maps_to (fun _ hx => keys_of_inj hx) (fun x => peak P A (keys x)),mul_sum]
  apply sum_le_sum
  intro K hK
  calc
    _ = ∑ _x ∈ (injSet Q k).filter (fun x => keys x = K), peak P A K :=
      sum_congr rfl (fun x hx => congrArg (peak P A) (mem_filter.mp hx).2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fibre_card hK)) peak_nn

theorem cost_le (A : Table) (P : Finset ℕ) (hm : 0 < Q.card) (hk : k ≤ Q.card) :
    cost Q P A k ≤ avgPeak Q P A k + loss k Q.card := by
  have ht : 0 < (Q.card.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hX : 0 < (Q.card:ℝ)^k := by positivity
  have h1 : (Q.card.descFactorial k:ℝ) ≤ (Q.card:ℝ)^k := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have he : (∑ x : Tuple k Q, error P A x) =
      (∑ x ∈ injSet Q k, peak P A (keys x)) + (((Q.card:ℝ)^k) - Q.card.descFactorial k) := by
    have hsum := card_filter_add_card_filter_not (s:=(univ : Finset (Tuple k Q))) Function.Injective
    rw [show (univ.filter Function.Injective : Finset (Tuple k Q)) = injSet Q k from rfl,
      inj_card,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hsum
    simp only [error,sum_ite,sum_const,nsmul_eq_mul,mul_one]
    apply congrArg (_ + ·)
    rw [← Nat.cast_pow,← hsum,Nat.cast_add]
    ring
  have hb : (∑ x ∈ injSet Q k, peak P A (keys x)) ≤
      (Q.card:ℝ)^k * avgPeak Q P A k := by
    apply (inj_sum A P Q k).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 avgPeak_nn)
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,avgPeak]
    apply le_of_eq
    field_simp
  have hu := loss_le hm (Nat.le_succ _) le_rfl k
  rw [cost,mu_eq,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Nat.cast_pow,he,add_div,
    sub_div,div_self hX.ne']
  exact add_le_add ((div_le_iff₀ hX).mpr (by rwa [mul_comm])) hu

end
end Subtable


/- PrimeMatrix.Pr8Compare -/
/-! A shared part of two finite uniform laws. The comparison does not assume equal denominators. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix.Community.Walk
open scoped Classical
variable {α β : Type} {a u : Finset α} {b : Finset β} {H : ℝ}

theorem shared (ha : a.Nonempty) (hu : u ⊆ a) (hh : (a.card:ℝ) ≤ H)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, f x ≤ 1) :
    ∑ x ∈ u, f x ≤ H * av a f ∧ H * av a f ≤ H - u.card + ∑ x ∈ u, f x := by
  have hp : (0:ℝ) < a.card := by exact_mod_cast card_pos.mpr ha
  have hl (g : α → ℝ) (h : ∀ x, 0 ≤ g x) :
      ∑ x ∈ u, g x ≤ H * av a g := by
    have hc := sum_le_sum_of_subset_of_nonneg (f:=g) hu (fun i _ _ => h i)
    have hd := mul_le_mul_of_nonneg_right hh
      (show 0 ≤ av a g from div_nonneg (sum_nonneg fun i _ => h i) hp.le)
    rw [av,mul_div_cancel₀ _ hp.ne'] at hd
    exact hc.trans hd
  refine ⟨hl f hf,?_⟩
  have hs := hl (fun x => 1-f x) (fun x => sub_nonneg.mpr (hg x))
  rw [av,sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one,sub_div,div_self hp.ne'] at hs
  unfold av
  linarith

theorem compare (hu : u ⊆ a) (hn : u.Nonempty) (ha : (a.card:ℝ) ≤ H)
    (hb : (b.card:ℝ) ≤ H) (g : α → β) (h : Set.MapsTo g u b) (hi : Set.InjOn g u)
    (f : α → Prop) (p : β → Prop) (he : ∀ x ∈ u, f x ↔ p (g x)) :
    |av a (fun x => ind (f x)) - av b (fun y => ind (p y))| ≤ 1 - u.card/H := by
  have h0 := hn.mono hu
  have hp : 0 < H := lt_of_lt_of_le (by exact_mod_cast card_pos.mpr h0) ha
  have hh : u.image g ⊆ b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h hx
  have h1 := shared h0 hu ha (f:=fun x => ind (f x)) (fun _ => ind_nn _) (fun _ => ind_le _)
  have h2 := shared ((hn.image g).mono hh) hh hb (f:=fun y => ind (p y))
    (fun _ => ind_nn _) (fun _ => ind_le _)
  have eq := sum_congr (s₁:=u) rfl (fun x hx => congrArg ind (propext (he x hx)))
  rw [sum_image hi,card_image_of_injOn hi,← eq] at h2
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,mul_sub H 1,mul_div_cancel₀ _ hp.ne',abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

theorem two_losses {N m k : ℕ} (hm : 0 < m) (hN : m ≤ N+1) (h : N ≤ m) :
    1 - ((m.descFactorial k:ℝ)*N.descFactorial k)/((m:ℝ)^k*m^k) ≤ 2 * loss k m := by
  let a := (m.descFactorial k:ℝ) / (m:ℝ)^k
  let b := (N.descFactorial k:ℝ) / (m:ℝ)^k
  have hu : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul];exact_mod_cast Nat.descFactorial_le_pow m k))
  have hv : 0 ≤ 1-b := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by rw [one_mul];exact_mod_cast (Nat.descFactorial_le_pow N k).trans (Nat.pow_le_pow_left h k)))
  have hu' : 1-a ≤ loss k m := loss_le hm (Nat.le_succ _) le_rfl k
  have hv' : 1-b ≤ loss k m := loss_le hm hN h k
  rw [← div_mul_div_comm]
  change 1 - a*b ≤ _
  linarith [mul_nonneg hu hv]

end
end Subtable


/- PrimeMatrix.Pr8Draw -/
/-! The exact ordered draw and Boolean perturbation in the archived question. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
abbrev Mask (k : ℕ) := Fin k → Fin k → Bool
abbrev Draw (n k : ℕ) := (Fin k → Fin n) × (Fin k → Fin (rows n).card)
abbrev Odds (n k : ℕ) := Tuple k (rows n) × Tuple k (pool n)
abbrev leg := tr SieveMoment.jac
variable {n k : ℕ}
def draws (n k : ℕ) := (univ : Finset (Draw n k)).filter fun t =>
  Function.Injective t.1 ∧ Function.Injective t.2 ∧ ∀ i, (t.1 i).val ∈ rows n
def target (D : Mask k) (u : Fin k → Bool) (t : Draw n k) : Prop :=
  ∃ V : Finset (Fin k), ∀ j, (∑ i ∈ V, (bit (t.1 i).val (t.2 j).val +
    (D i j).toNat)) % 2 = (u j).toNat
def vec (u : Fin k → Bool) : Vec k := fun j => (u j).toNat
def mask (D : Mask k) : Fin k → Vec k := fun j i => (D i j).toNat

theorem draw_eq (n : ℕ) (D : Mask k) (u : Fin k → Bool) :
    drawProb n k D u = av (draws n k) (fun t => ind (target D u t)) := by
  unfold av ind
  rw [sum_boole]
  unfold drawProb draws target
  dsimp only
  congr 3
  ext t
  simp only [mem_filter]

def rowOf (q : ↥(rows n)) : Fin n := ⟨q,mem_range.mp (mem_filter.mp q.property).1⟩
theorem index_ex (p : ↥(pool n)) : ∃ j : Fin (rows n).card, prime j.val = p.val := by
  obtain ⟨j,hj,he⟩ := mem_image.mp p.property
  exact ⟨⟨j,(mem_Ico.mp hj).2⟩,he⟩
def indexOf (p : ↥(pool n)) := (index_ex p).choose
theorem index_of (p : ↥(pool n)) : prime (indexOf p).val = p.val := (index_ex p).choose_spec

def encode (t : Odds n k) : Draw n k := (rowOf ∘ t.1, indexOf ∘ t.2)
def allowed (n k : ℕ) := injSet (rows n) k ×ˢ injSet (pool n) k

theorem inj_row : Function.Injective (rowOf (n:=n)) :=
  fun _ _ he => Subtype.ext (congrArg Fin.val he)
theorem inj_col : Function.Injective (indexOf (n:=n)) := by
  intro x y he
  exact Subtype.ext (by rw [← index_of x,he,index_of])
theorem inj_encode : Function.Injective (encode (n:=n) (k:=k)) := by
  intro x y he
  apply Prod.ext
  · exact funext fun i => inj_row (congrArg (fun t : Draw n k => t.1 i) he)
  · exact funext fun i => inj_col (congrArg (fun t : Draw n k => t.2 i) he)
theorem maps_encode : Set.MapsTo (encode (n:=n) (k:=k)) (allowed n k) (draws n k) := by
  intro t ht
  obtain ⟨hx,hy⟩ := mem_product.mp ht
  exact mem_filter.mpr ⟨mem_univ _,inj_row.comp (mem_filter.mp hx).2,
    inj_col.comp (mem_filter.mp hy).2,fun i => (t.1 i).property⟩

theorem card_draws : (draws n k).card ≤ (rows n).card^k * (rows n).card^k := by
  let f (t : ↥(draws n k)) : Tuple k (rows n) × (Fin k → Fin (rows n).card) :=
    (fun i => ⟨(t.val.1 i).val,(mem_filter.mp t.property).2.2.2 i⟩, t.val.2)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun i => Fin.ext (congrArg (fun z => ((Prod.fst z : Tuple k (rows n)) i).val) he)
    · exact (show (f x).2 = (f y).2 from congrArg Prod.snd he)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective f hi

theorem encode_win (D : Mask k) (u : Fin k → Bool) (t : Odds n k) :
    wins leg (mask D) (vec u) t.1 t.2 ↔ target D u (encode t) := by
  have h (V : Finset (Fin k)) (j : Fin k) :
      checkSum V (feed (pool n) leg (mask D) t.1 j (t.2 j)) = vec u j ↔
      (∑ i ∈ V, (bit ((encode t).1 i).val ((encode t).2 j).val +
        (D i j).toNat)) % 2 = (u j).toNat := by
    have hu := (u j).toNat_le
    change (∑ i ∈ V, (cell leg (t.1 i).val (t.2 j).val + ((D i j).toNat:F))) =
      ((u j).toNat:F) ↔ (∑ i ∈ V, (bit (t.1 i).val (indexOf (t.2 j)).val +
        (D i j).toNat)) % 2 = (u j).toNat
    have he (i : Fin k) : cell leg (t.1 i).val (t.2 j).val =
        (bit (t.1 i).val (indexOf (t.2 j)).val:F) := by
      have hw := cell_bit (t.1 i).property (indexOf (t.2 j)).isLt
      rw [index_of] at hw
      exact hw
    simp only [he,← Nat.cast_add,← Nat.cast_sum,F,ZMod.natCast_eq_natCast_iff,Nat.ModEq,
      Nat.mod_eq_of_lt (show (u j).toNat < 2 by omega)]
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨V,hV⟩ := as_subset l
    refine ⟨V,fun j => (h V j).mp ?_⟩
    have he := hl j (mem_univ _)
    rw [hV] at he
    exact he
  · rintro ⟨V,hV⟩
    exact ⟨checkSum V,fun j _ => (h V j).mpr (hV j)⟩

end
end Subtable


/- PrimeMatrix.Pr8Finite -/
/-! Finite PR08, before the use of any large-sieve or density hypothesis. -/
namespace Subtable
noncomputable section
open Finset Module PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {n k L : ℕ}

set_option maxHeartbeats 1400000 in
theorem compare_draw (hk : 1 ≤ k) (hp : k ≤ (pool n).card)
    (D : Mask k) (u : Fin k → Bool) :
    |iid (rows n) (pool n) leg (mask D) (vec u) - drawProb n k D u| ≤
      2 * loss k (rows n).card := by
  let m := (rows n).card
  let N := (pool n).card
  have he : N = m - 1 := size_pool n
  have hm : 0 < m := by change k ≤ N at hp; omega
  have hl : N ≤ m := by omega
  have hu : (allowed n k).card = m.descFactorial k * N.descFactorial k := by
    rw [allowed,card_product,inj_card,inj_card]
  have hn : (allowed n k).Nonempty := card_pos.mp (by
    rw [hu]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr (hp.trans hl)) (Nat.descFactorial_pos.mpr hp))
  have ha : ((univ : Finset (Odds n k)).card:ℝ) ≤ (m:ℝ)^k*m^k := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_coe,Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_left (m^k) (Nat.pow_le_pow_left hl k)
  have hb : ((draws n k).card:ℝ) ≤ (m:ℝ)^k*m^k := by exact_mod_cast card_draws
  have hv := compare (subset_univ _) hn ha hb encode maps_encode inj_encode.injOn
    (fun t => wins leg (mask D) (vec u) t.1 t.2) (target D u) (fun t _ => encode_win D u t)
  rw [hu,Nat.cast_mul] at hv
  rw [draw_eq]
  have heq : iid (rows n) (pool n) leg (mask D) (vec u) =
      av (univ : Finset (Odds n k)) (fun t => ind (wins leg (mask D) (vec u) t.1 t.2)) :=
    (mu_pair (fun t : Odds n k => ind (wins leg (mask D) (vec u) t.1 t.2))).symm
  rw [heq]
  exact hv.trans (two_losses hm (by omega) hl)

theorem finite_bound (hL : L < k) (hp : k ≤ (pool n).card)
    (D : Mask k) (u : Fin k → Bool) (hu : ∃ j, u j = true) :
    |drawProb n k D u - refRate k| ≤
      (256 + 2*L)*(front n k + loss k (rows n).card) +
      256*(back n k + loss k (pool n).card) + 2*loss k (rows n).card +
      (2*power L + power k + (5/6:ℝ)^k) := by
  have hk : 1 ≤ k := by omega
  have hm : k ≤ (rows n).card := by rw [size_pool] at hp;omega
  let : Nonempty ↥(rows n) := (card_pos.mp (hk.trans hm)).to_subtype
  let : Nonempty ↥(pool n) := (card_pos.mp (hk.trans hp)).to_subtype
  have ha : signs leg (rows n) (pool n) :=
    tr_signs (jac_signs (valid_pool n) (valid_rows n) (separated n).symm)
  obtain ⟨i,hi⟩ := hu
  have hb : ∃ j, vec u j = 1 := ⟨i,by simp [vec,hi]⟩
  have h1 := iid_bound ha hL (mask D) hb
  have h2 := compare_draw hk hp D u
  rw [abs_sub_comm] at h2
  have h3 : cost (rows n) (pool n) leg k ≤ front n k + loss k (rows n).card :=
    cost_le _ _ (hk.trans hm) hm
  have h4 : cost (pool n) (rows n) (tr leg) k ≤ back n k + loss k (pool n).card :=
    cost_le _ _ (hk.trans hp) hp
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 256+2*L)
  linarith [abs_sub_le (drawProb n k D u) (iid (rows n) (pool n) leg (mask D) (vec u)) (refRate k)]

def budget (C ε : ℝ) (n k : ℕ) :=
  C*k*Real.sqrt (scale n ε)/(pool n).card + loss k (pool n).card

theorem hb_bound (H : SieveMoment.HB) {ε : ℝ} (he : 0 < ε) :
    ∃ C > 0, ∀ n k L : ℕ, 1 ≤ n → L < k → k ≤ (pool n).card →
    ∀ (D : Mask k) (u : Fin k → Bool), (∃ j, u j = true) →
    |drawProb n k D u - refRate k| ≤ (514+2*L) * budget C ε n k +
      (2*power L + power k + (5/6:ℝ)^k) := by
  obtain ⟨C,hC,h⟩ := actual_means H he
  refine ⟨C,hC,fun n k L hn hL hp D u hu => ?_⟩
  have hk : 1 ≤ k := by omega
  have hm : (pool n).card ≤ (rows n).card := by rw [size_pool];omega
  have hv : (0:ℝ) < (pool n).card := by exact_mod_cast hk.trans hp
  have hx : 0 ≤ scale n ε := by unfold scale; positivity
  obtain ⟨h1,h2⟩ := h n k hn hk hp
  have h3 := h2.trans (div_le_div_of_nonneg_left (by positivity) hv (Nat.cast_le.mpr hm))
  have h4 : loss k (rows n).card ≤ loss k (pool n).card :=
    div_le_div_of_nonneg_left (by positivity) hv (Nat.cast_le.mpr hm)
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h4) (by positivity : (0:ℝ) ≤ 256 + 2*L)
  have h6 : 0 ≤ C*k*Real.sqrt (scale n ε)/(pool n).card := by positivity
  apply (finite_bound hL hp D u hu).trans
  unfold budget
  linarith

end
end Subtable


/- PrimeMatrix.Pr8Scale -/
/-! Absorbing logarithms in a fixed fraction of the exponent gap. -/
namespace Subtable
noncomputable section
open Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical
variable {c η C : ℝ}

theorem large_pool (hc : 0 < c) (he : 0 < η) (hh : η < 1/2) :
    ∀ᶠ n : ℕ in atTop, thick c n → (n:ℝ)^(1-η/4) ≤ (pool n).card := by
  have hl := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by linarith : 0 < η/4)).def
    (show 0 < c/2 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl,
    eventually_ge_atTop 2] with n h hn
  intro hg
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hp := Real.log_pos hn1
  change ‖Real.log n ^ (2:ℝ)‖ ≤ c/2 * ‖(n:ℝ)^(η/4)‖ at h
  rw [Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(η/4))] at h
  have h1 : 2*(n:ℝ)^(1-η/4) ≤ (rows n).card := by
    apply le_trans _ hg
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 2*(n:ℝ)^(1-η/4)*(c/2*(n:ℝ)^(η/4)) := by gcongr
      _ = c*((n:ℝ)^(1-η/4)*(n:ℝ)^(η/4)) := by ring
      _ = _ := by rw [← Real.rpow_add hn0,sub_add_cancel,Real.rpow_one]
  have h2 := Real.one_le_rpow hn1.le (show 0 ≤ 1-η/4 by linarith)
  have h3 : ((rows n).card:ℝ) ≤ (pool n).card+1 := by
    exact_mod_cast (show (rows n).card ≤ (pool n).card+1 by rw [size_pool];omega)
  linarith

theorem scale_eq {n : ℕ} (hn : 1 ≤ n) (η : ℝ) :
    Real.sqrt (scale n (η/8)) = (n:ℝ)^(1/2+η/4) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h : scale n (η/8) = (n:ℝ)^(1+η/2) := by
    rw [scale,Real.rpow_add hp,Real.rpow_one,← Real.rpow_mul_natCast hp.le]
    congr 2
    push_cast
    ring
  rw [h,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
  congr 1
  ring

theorem decay {n k : ℕ} (hC : 0 < C) (he : 0 < η) (hn : 1 ≤ n)
    (hk : (k:ℝ) ≤ (n:ℝ)^(1/2-η)) (hm : (n:ℝ)^(1-η/4) ≤ (pool n).card) :
    k ≤ (pool n).card ∧ budget C (η/8) n k ≤ (C+2)*(n:ℝ)^(-(η/2)) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have ht : (0:ℝ) < (pool n).card := lt_of_lt_of_le (by positivity) hm
  refine ⟨Nat.cast_le.mp (hk.trans ((Real.rpow_le_rpow_of_exponent_le h1
    (by linarith : 1/2-η ≤ 1-η/4)).trans hm)),?_⟩
  rw [budget,loss,scale_eq hn,add_mul]
  apply add_le_add
  · calc
      _ ≤ C*(n:ℝ)^(1/2-η)*(n:ℝ)^(1/2+η/4)/(n:ℝ)^(1-η/4) := by gcongr
      _ = _ := by
        rw [mul_assoc,mul_div_assoc,← Real.rpow_add hp,← Real.rpow_sub hp,
          show (1:ℝ)/2-η+(1/2+η/4)-(1-η/4) = -(η/2) by ring]
  · calc
      _ ≤ 2*((n:ℝ)^(1/2-η))^2/(n:ℝ)^(1-η/4) := by gcongr
      _ ≤ _ := by
        rw [mul_div_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_sub hp]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.rpow_le_rpow_of_exponent_le h1
        push_cast
        linarith

end
end Subtable


/- PrimeMatrix.Pr8Reduction -/
/-! Frozen PR08 with precisely two analytic inputs. No matrix hypothesis. -/
namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community LastColumns
open scoped Classical

theorem eventual_estimate {c : ℝ} (hc : 0 < c) (H : SieveMoment.HB)
    {η : ℝ} (he : 0 < η) (hh : η < 1/2) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (hs : ∀ᶠ n : ℕ in atTop, (f n:ℝ) ≤ (n:ℝ)^(1/2-η)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, thick c n → f n ≤ (rows n).card ∧
      ∀ (D : Mask (f n)) (u : Fin (f n) → Bool), (∃ j, u j = true) →
      |drawProb n (f n) D u - refRate (f n)| ≤ δ := by
  obtain ⟨C,hC,h⟩ := hb_bound H (show 0 < η/8 by linarith)
  obtain ⟨L,hL⟩ := (power_limit.eventually (gt_mem_nhds (by linarith : 0 < δ/8))).exists
  have hn := (tendsto_rpow_neg_atTop (by linarith : 0 < η/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun n : ℕ => (514+2*(L:ℝ))*((C+2)*(n:ℝ)^(-(η/2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((hn.const_mul (C+2)).const_mul (514+2*(L:ℝ)))
  have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num)).comp hf
  have hv : 0 < δ/4 := by linarith
  filter_upwards [eventually_ge_atTop 1,large_pool hc he hh,hs,hf.eventually (eventually_gt_atTop L),
    ht.eventually (gt_mem_nhds hv), (power_limit.comp hf).eventually (gt_mem_nhds hv),
    ht'.eventually (gt_mem_nhds hv)] with n hn1 hm hk hl hu hp hq
  intro hg
  obtain ⟨hm',hb⟩ := decay hC he hn1 hk (hm hg)
  refine ⟨hm'.trans (by rw [size_pool];omega),fun D u hw => ?_⟩
  apply (h n (f n) L hn1 hl hm' D u hw).trans
  change power L < δ/8 at hL
  change power (f n) < δ/4 at hp
  change (5/6:ℝ)^f n < δ/4 at hq
  change (514+2*(L:ℝ))*((C+2)*(n:ℝ)^(-(η/2))) < δ/4 at hu
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 514+2*L)]

theorem pr08 {c : ℝ} (hc : 0 < c) (G : AlmostThick c) (H : SieveMoment.HB) : PR08 := by
  intro η he hh f _ hf hs δ hd ε hε
  have ht : Tendsto f atTop atTop := tendsto_atTop.2 fun b => eventually_atTop.2 (hf b)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventual_estimate hc H he hh f ht (eventually_atTop.2 hs) hd)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (G B ε hε)
  refine ⟨max 8 X,le_max_left _ _,fun Y hy => ?_⟩
  apply lt_of_le_of_lt _ (hX Y ((le_max_right _ _).trans hy))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hsn,hbad⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hsn,?_⟩
  by_cases hb : n < B
  · exact Or.inl hb
  right
  intro hg
  obtain ⟨hm,hw⟩ := hB n (le_of_not_gt hb) hg
  rcases hbad with hlt|⟨D,u,hu,hdet⟩
  · exact (not_lt.mpr hm) hlt
  · apply (not_lt.mpr (hw D u hu))
    dsimp only [refRate,P,LastColumns.f,drawProb,rows,bit]
    simp only [div_pow,one_pow]
    exact hdet

end
end Subtable


/- PrimeMatrix.Pr8Pivot -/
/-! The fixed nonzero label has an exact one-coordinate formula. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk LastColumns
open scoped Classical
variable {k : ℕ} {A : Table} {Q P : Finset ℕ}

theorem fixed_pivot (k : ℕ) : refRate (k+1) = (1-power (k+1)) * w k k := by
  rw [fixed_label,← diagonal_mix,← diagonal_mix,
    div_eq_iff (show 1-power (k+1) ≠ 0 from (BalanceLaw.f_pos k).ne')]
  have hv (h : ℕ) (hh : h ≤ k) :
      rect 0 (k+1) h * (power h-power (k+1)) =
        (1-power (k+1)) * (rect 0 k h * power h) * (1-power (k+1)) := by
    have he : power h - power (k+1) = power h * f (k-h) := by
      have hsum := power_sum h (k-h+1)
      rw [show h+(k-h+1)=k+1 by omega] at hsum
      change _ = power h * (1-power (k-h+1))
      rw [hsum];ring
    simp only [rect,zero_add,he,show k+1-h=k-h+1 by omega,Pstep k,Pstep (k-h)]
    have h1 := (posP h).ne'
    have h2 := (posP (k-h)).ne'
    have h3 := (BalanceLaw.f_pos (k-h)).ne'
    rw [show f k = 1-power (k+1) from rfl]
    field_simp
  have ht : mix 0 (k+1) power - power (k+1) =
      ∑ h ∈ range (k+1), rect 0 (k+1) h * (power h - power (k+1)) := by
    calc
      _ = mix 0 (k+1) power - mix 0 (k+1) (fun _ => 1) * power (k+1) := by rw [norm_mix,one_mul]
      _ = ∑ h ∈ range (k+1+1), rect 0 (k+1) h * (power h - power (k+1)) := by
        simp only [mix,mul_one,sum_mul,mul_sub,sum_sub_distrib]
      _ = _ := by rw [sum_range_succ];simp
  rw [ht,mix,mul_sum,sum_mul]
  exact sum_congr rfl fun i hi => hv i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem empty_pivot {D : Fin (k+1) → Vec (k+1)} {x : Tuple (k+1) Q}
    {y : Tuple (k+1) P} {b : Vec (k+1)} {j : Fin (k+1)} (hb : b j = 1)
    (hz : column A D x y j = 0) :
    completeAt (feed P A D x) b (univ \ {j}) (fits (feed P A D x) b {j} y) = 0 := by
  have hn : ∀ l, l ∉ fits (feed P A D x) b {j} y := by
    intro l hl
    have he : l (column A D x y j) = b j := hl j (mem_singleton_self _)
    rw [hz,map_zero,hb] at he
    exact zero_ne_one he
  simp [completeAt,ind,hn,mu_eq]

theorem single_failure {D : Fin k → Vec k} {x : Tuple k Q} {y : Tuple k P} {j : Fin k}
    (hz : column A D x y j ≠ 0) : ¬fails A D {j} x y := by
  rintro ⟨J,hJ,hn,h⟩
  have hsub := mem_powerset.mp hJ
  have he : J = {j} := by
    obtain ⟨i,hi⟩ := hn
    have hij := mem_singleton.mp (hsub hi)
    exact Subset.antisymm hsub (singleton_subset_iff.mpr (hij ▸ hi))
  rw [relates,he,sum_singleton] at h
  exact hz h

theorem projection [Nonempty ↥P] (ha : signs A Q P) (D : Fin k → Vec k) (j : Fin k)
    (x : Tuple k Q) :
    |mu (fun y : Tuple k P => ind (column A D x y j = 0)) - power k| ≤ error P A x := by
  have hc : Bias (univ : Finset (Tuple k P)) (fun y => column A D x y j) (error P A x) := by
    simpa only [sum_singleton,card_singleton,pow_one,column] using sum_bias (walsh ha x) D {j}
  have hu := certified_error univ_nonempty (err_nn x) (affine_cert hc ⊥ 0
    (fun y => ind (column A D x y j = 0)) (by intros; simp [ind]))
  rw [show cod (⊥ : Submodule F (Vec k)) = k by simp [cod,Vec]] at hu
  exact hu

end
end Subtable


/- PrimeMatrix.Pr8Small -/
/-! Uniform control for fixed dimensions, including k=1. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {k : ℕ} {Q P : Finset ℕ} {A : Table}

theorem small_row [Nonempty ↥P] (ha : signs A Q P) (D : Fin (k+1) → Vec (k+1))
    {b : Vec (k+1)} {j : Fin (k+1)} (hb : b j = 1) (x : Tuple (k+1) Q) :
    |mu (fun y : Tuple (k+1) P => ind (wins A D b x y)) - refRate (k+1)| ≤
      2 * ((k+1:ℕ):ℝ) * error P A x := by
  let z := fun y : Tuple (k+1) P => ind (column A D x y j = 0)
  let v := fun y : Tuple (k+1) P => completeAt (feed P A D x) b
    (univ \ {j}) (fits (feed P A D x) b {j} y)
  have h0 := err_nn (P:=P) (A:=A) x
  have hv (y : Tuple (k+1) P) :
      |(v y + w k k * z y) - w k k| ≤ 2 * k * error P A x := by
    by_cases h : column A D x y j = 0
    · unfold v z
      rw [empty_pivot hb h,ind_yes h,mul_one,zero_add,sub_self,abs_zero]
      positivity
    · have hu := play_close ha (Nat.succ_pos k)
        (by rw [card_singleton];omega : ({j} : Finset (Fin (k+1))).card+k=k+1)
        (b:=b) ⟨j,mem_singleton_self _,hb⟩ x y D
      rw [ind_no (single_failure h),add_zero] at hu
      rw [show z y = 0 from ind_no h,mul_zero,add_zero]
      exact hu
  have he := mu_abs hv
  rw [mu_add,mu_mul,mu_const] at he
  have hp : |mu z - power (k+1)| ≤ error P A x := projection ha D j x
  have ht : |w k k * (mu z - power (k+1))| ≤ error P A x := by
    rw [abs_mul,abs_of_nonneg (w_bounds k k).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w_bounds k k).2).trans hp
  unfold wins
  rw [split_fits _ _ {j},fixed_pivot]
  change |mu v - (1-power (k+1))*w k k| ≤ _
  push_cast
  rw [abs_le] at he ht ⊢
  constructor <;> linarith [he.1,he.2,ht.1,ht.2]

theorem small_iid [Nonempty ↥Q] [Nonempty ↥P] (ha : signs A Q P)
    (hk : 1 ≤ k) (D : Fin k → Vec k) {b : Vec k} (hb : ∃ j, b j = 1) :
    |iid Q P A D b - refRate k| ≤ 2 * k * cost Q P A k := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨j,hj⟩ := hb
    have h := mu_abs (small_row ha D hj)
    rw [mu_mul] at h
    exact h

theorem small_draw {n : ℕ} (hk : 1 ≤ k) (hp : k ≤ (pool n).card)
    (D : Mask k) (u : Fin k → Bool) (hu : ∃ j, u j = true) :
    |drawProb n k D u - refRate k| ≤
      2 * k * (front n k + loss k (rows n).card) + 2*loss k (rows n).card := by
  have hm : k ≤ (rows n).card := by rw [size_pool] at hp;omega
  let : Nonempty ↥(rows n) := (card_pos.mp (hk.trans hm)).to_subtype
  let : Nonempty ↥(pool n) := (card_pos.mp (hk.trans hp)).to_subtype
  have ha : signs leg (rows n) (pool n) :=
    tr_signs (jac_signs (valid_pool n) (valid_rows n) (separated n).symm)
  obtain ⟨i,hi⟩ := hu
  have hb : ∃ j, vec u j = 1 := ⟨i,by simp [vec,hi]⟩
  have h1 := small_iid ha hk (mask D) hb
  have h2 := compare_draw hk hp D u
  rw [abs_sub_comm] at h2
  have h3 : cost (rows n) (pool n) leg k ≤ front n k + loss k (rows n).card :=
    cost_le _ _ (hk.trans hm) hm
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2*k)
  linarith [abs_sub_le (drawProb n k D u) (iid (rows n) (pool n) leg (mask D) (vec u)) (refRate k)]

end
end Subtable


/- PrimeMatrix.Pr8Strong -/
/-! One exceptional set simultaneously for every k, D and nonzero u. -/
namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical

theorem all_sizes_bound (H : SieveMoment.HB) {ε : ℝ} (he : 0 < ε) :
    ∃ C > 0, ∀ n k L : ℕ, 1 ≤ n → 1 ≤ k → k ≤ (pool n).card →
    ∀ (D : Mask k) (u : Fin k → Bool), (∃ j, u j = true) →
    |drawProb n k D u - refRate k| ≤ (514+2*L) * budget C ε n k +
      (3*power L + (5/6:ℝ)^L) := by
  obtain ⟨C,hC,h⟩ := actual_means H he
  refine ⟨C,hC,fun n k L hn hk hp D u hu => ?_⟩
  have hm : (pool n).card ≤ (rows n).card := by rw [size_pool];omega
  have hv : (0:ℝ) < (pool n).card := by exact_mod_cast hk.trans hp
  have hx : 0 ≤ scale n ε := by unfold scale; positivity
  obtain ⟨h1,h2⟩ := h n k hn hk hp
  have h3 := h2.trans (div_le_div_of_nonneg_left (by positivity) hv (Nat.cast_le.mpr hm))
  have h4 : loss k (rows n).card ≤ loss k (pool n).card :=
    div_le_div_of_nonneg_left (by positivity) hv (Nat.cast_le.mpr hm)
  have h6 : 0 ≤ C*k*Real.sqrt (scale n ε)/(pool n).card := by positivity
  have h7 : 0 ≤ loss k (pool n).card := by unfold loss;positivity
  unfold budget
  rcases lt_or_ge L k with hL|hL
  · have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h4) (by positivity : (0:ℝ) ≤ 256 + 2*L)
    have h8 : power k ≤ power L :=
      pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) hL.le
    have h9 := pow_le_pow_of_le_one (by norm_num : 0 ≤ (5/6:ℝ)) (by norm_num) hL.le
    apply (finite_bound hL hp D u hu).trans
    linarith
  · have h5 := mul_le_mul (show (2:ℝ)*k ≤ 2*L by gcongr) (add_le_add h1 h4)
      (add_nonneg (show 0 ≤ front n k from avgPeak_nn) (by unfold loss;positivity)) (by positivity)
    apply (small_draw hk hp D u hu).trans
    linarith [power_nonneg L,show 0 ≤ (5/6:ℝ)^L by positivity]

theorem uniform_on_thick {c η δ : ℝ} (hc : 0 < c) (H : SieveMoment.HB)
    (he : 0 < η) (hh : η < 1/2) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, thick c n → goodSizes η δ n := by
  obtain ⟨C,hC,h⟩ := all_sizes_bound H (show 0 < η/8 by linarith)
  have hv : Tendsto (fun L : ℕ => 3*power L + (5/6:ℝ)^L) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (power_limit.const_mul 3).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num))
  have hh' : 0 < δ/2 := by linarith
  obtain ⟨L,hL⟩ := (hv.eventually (gt_mem_nhds hh')).exists
  have hn := (tendsto_rpow_neg_atTop (by linarith : 0 < η/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun n : ℕ => (514+2*(L:ℝ))*((C+2)*(n:ℝ)^(-(η/2)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((hn.const_mul (C+2)).const_mul (514+2*(L:ℝ)))
  filter_upwards [eventually_ge_atTop 1,large_pool hc he hh,ht.eventually (gt_mem_nhds hh')]
    with n hn1 hm hu
  intro hg k hk hs
  obtain ⟨hm',hb⟩ := decay hC he hn1 hs (hm hg)
  refine ⟨hm'.trans (by rw [size_pool];omega),fun D u hw => ?_⟩
  apply (h n k L hn1 hk hm' D u hw).trans
  change 3*power L + (5/6:ℝ)^L < δ/2 at hL
  change (514+2*(L:ℝ))*((C+2)*(n:ℝ)^(-(η/2))) < δ/2 at hu
  linarith [mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 514+2*L)]

theorem simultaneous_pr08 {c : ℝ} (hc : 0 < c) (G : AlmostThick c) (H : SieveMoment.HB) :
    SizeDensity := by
  intro η he hh δ hd B ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (uniform_on_thick hc H he hh hd)
  filter_upwards [G (max B N) ε hε] with X hX
  apply lt_of_le_of_lt _ hX
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hs,hb⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hs,?_⟩
  by_cases ht : n < max B N
  · exact Or.inl ht
  exact Or.inr fun hg => (hb.resolve_left (by omega)) (hN n (by omega) hg)

end
end Subtable


/- PrimeMatrix.Pr8Density -/
/-! From the ordinary unweighted almost-all Goldbach estimate to the precise sample in PR08. -/
namespace Subtable
noncomputable section
open Finset Filter Topology PrimeMatrix PrimeMatrix.Community
open scoped Classical
def ordered (n : ℕ) := (range n).filter fun p => Nat.Prime p ∧ Nat.Prime (n-p)
def evens (X : ℕ) := (Icc 2 X).filter Even
def enough (a : ℝ) (n : ℕ) := a*n/(Real.log n)^2 ≤ ((ordered n).card:ℝ)
def GoldbachBulk : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (((evens X).filter fun n => ¬ enough a n).card:ℝ) < ε*X

theorem pairs (n : ℕ) : (ordered n).card ≤ 2*(rows n).card+3 := by
  let s := rows n
  let t := s.image (fun q => n-q)
  let r : Finset ℕ := {2,n-2,n/2}
  have hr : r.card ≤ 3 := by
    unfold r
    exact le_trans (card_insert_le _ _) (Nat.succ_le_succ (card_le_two))
  have h : ordered n ⊆ (s ∪ t) ∪ r := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hp
    have hn := mem_range.mp ha
    by_cases h0 : p ∈ r
    · exact mem_union.mpr (Or.inr h0)
    simp only [r,mem_insert,mem_singleton,not_or] at h0
    have h1 := hb.odd_of_ne_two h0.1
    have h2 := hc.odd_of_ne_two (by omega)
    apply mem_union.mpr
    left
    apply mem_union.mpr
    by_cases hh : n < 2*p
    · exact Or.inl (mem_filter.mpr ⟨ha,hh,hb,h1,hc,h2⟩)
    right
    have hu := hb.pos
    refine mem_image.mpr ⟨n-p,?_,by omega⟩
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hc,h2,?_⟩
    rw [Nat.sub_sub_self hn.le]
    exact ⟨hb,h1⟩
  have h' := (card_le_card h).trans (card_union_le _ _)
  have ht : t.card ≤ s.card := card_image_le
  have hs := card_union_le s t
  change _ ≤ 2*s.card+3
  omega

theorem many {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, enough a n → thick (a/4) n ∧ (rows n).Nonempty := by
  have hl := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < a/6 by positivity)
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl,
    eventually_ge_atTop 2] with n h hn
  intro hg
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hp := Real.log_pos hn1
  change ‖Real.log n ^ (2:ℝ)‖ ≤ a/6 * ‖(n:ℝ)^(1:ℝ)‖ at h
  rw [Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))] at h
  have hv : (6:ℝ) ≤ a*n/(Real.log n)^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hu : a*n/(Real.log n)^2 ≤ 2*(rows n).card+3 :=
    hg.trans (by exact_mod_cast pairs n)
  refine ⟨?_,card_pos.mp (Nat.cast_pos.mp (show (0:ℝ) < (rows n).card by linarith))⟩
  unfold thick
  rw [show a/4*n/(Real.log n)^2 = (a*n/(Real.log n)^2)/4 by ring]
  linarith

theorem even_count (X : ℕ) : X/2 ≤ (evens X).card := by
  have h : (Icc 1 (X/2)).card = X/2 := by rw [Nat.card_Icc];omega
  rw [← h]
  apply card_le_card_of_injOn (fun i => i+i)
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr (by change 2 ≤ i+i ∧ i+i ≤ X; omega),i,rfl⟩
  · intro i _ j _ he
    change i+i = j+j at he
    omega

theorem relative_density (G : GoldbachBulk) : ∃ c > 0, AlmostThick c := by
  obtain ⟨a,ha,h⟩ := G
  obtain ⟨N,hN⟩ := eventually_atTop.mp (many ha)
  refine ⟨a/4,by positivity,fun B ε he => ?_⟩
  let r := min (1/16:ℝ) (ε/8)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  let R := max B N
  have ht : ∀ᶠ X : ℕ in atTop, (R:ℝ) < r*X := by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_gt_atTop ((R:ℝ)/r))] with X hX
    rw [mul_comm]
    exact (div_lt_iff₀ hr).mp hX
  filter_upwards [h r hr,ht,eventually_ge_atTop 8] with X hX hR hx
  let E := (evens X).filter fun n => ¬enough a n
  let U := E ∪ range R
  have hU : (U.card:ℝ) < 2*r*X := by
    have hu : (U.card:ℝ) ≤ (E.card:ℝ)+R := by
      exact_mod_cast ((card_union_le E (range R)).trans_eq (by rw [card_range]))
    change (E.card:ℝ) < r*X at hX
    linarith
  have outside (n : ℕ) (hn : n ∈ evens X) (h0 : n ∉ U) :
      B ≤ n ∧ thick (a/4) n ∧ n ∈ sample X := by
    have hm : R ≤ n := le_of_not_gt fun hl => h0 (mem_union.mpr (.inr (mem_range.mpr hl)))
    have hg : enough a n := by
      by_contra hh
      exact h0 (mem_union.mpr (.inl (mem_filter.mpr ⟨hn,hh⟩)))
    obtain ⟨hp,hv⟩ := hN n ((le_max_right B N).trans hm) hg
    exact ⟨(le_max_left _ _).trans hm,hp,mem_filter.mpr
      ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2,hv⟩⟩
  have hsub : evens X ⊆ sample X ∪ U := by
    intro n hn
    exact mem_union.mpr (or_iff_not_imp_right.mpr (fun h0 => (outside n hn h0).2.2))
  have hs : (X:ℝ) ≤ 4*(sample X).card := by
    have hc := (even_count X).trans ((card_le_card hsub).trans (card_union_le _ _))
    have hv : (X:ℝ) ≤ 2*((sample X).card+(U.card:ℝ))+1 := by
      exact_mod_cast (show X ≤ 2*((sample X).card+U.card)+1 by omega)
    have hu := mul_le_mul_of_nonneg_right (show r ≤ 1/16 from min_le_left _ _) (Nat.cast_nonneg X)
    linarith [show (8:ℝ) ≤ X by exact_mod_cast hx]
  have hw : ((sample X).filter fun n => n < B ∨ ¬ thick (a/4) n) ⊆ U := by
    intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    by_contra h0
    have hn' := mem_filter.mp hn
    obtain ⟨hl,hg,_⟩ := outside n (mem_filter.mpr ⟨hn'.1,hn'.2.1⟩) h0
    exact (hb.resolve_left (not_lt.mpr hl)) hg
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card hw)) (hU.trans_le ?_)
  linarith [mul_le_mul_of_nonneg_right (show r ≤ ε/8 from min_le_right _ _) (Nat.cast_nonneg X),
    mul_le_mul_of_nonneg_left hs he.le]

theorem main (G : GoldbachBulk) (H : SieveMoment.HB) : SizeDensity ∧ PR08 := by
  obtain ⟨c,hc,h⟩ := relative_density G
  have hS := simultaneous_pr08 hc h H
  exact ⟨hS,pr08_of_simultaneous hS⟩

end
end Subtable


/- PrimeMatrix.Pr8First -/
/-! A bound for the first dependence in any prescribed ordering of the columns. -/
namespace Subtable
noncomputable section
open Finset PrimeMatrix PrimeMatrix.Community PrimeMatrix.Community.Walk
open scoped Classical
variable {n k L : ℕ}

def dependent (D : Mask k) (T : Finset (Fin k)) (z : Draw n k) :=
  ∃ J ∈ T.powerset, J.Nonempty ∧ ∀ i : Fin k,
    (∑ j ∈ J, (bit (z.1 i).val (z.2 j).val + (D i j).toNat)) % 2 = 0

def depProb (n : ℕ) (D : Mask k) (T : Finset (Fin k)) :=
  av (draws n k) (fun t => ind (dependent D T t))

theorem encode_dep (D : Mask k) (T : Finset (Fin k)) (t : Odds n k) :
    fails leg (mask D) T t.1 t.2 ↔ dependent D T (encode t) := by
  have he (i j : Fin k) : cell leg (t.1 i).val (t.2 j).val =
      (bit (t.1 i).val (indexOf (t.2 j)).val:F) := by
    have h := cell_bit (t.1 i).property (indexOf (t.2 j)).isLt
    rw [index_of] at h
    exact h
  unfold fails dependent relates
  simp only [funext_iff,Finset.sum_apply,Pi.zero_apply,column,Pi.add_apply,stream,mask,
    he,← Nat.cast_add,← Nat.cast_sum,ZMod.natCast_eq_zero_iff,F,Nat.dvd_iff_mod_eq_zero,
    encode,Function.comp_apply,rowOf]

set_option maxHeartbeats 1400000 in
theorem dep_bound (hk : 1 ≤ k) (hp : k ≤ (pool n).card) (D : Mask k)
    (T : Finset (Fin k)) (ht : T.card + L = k) :
    depProb n D T ≤ 256*(front n k + loss k (rows n).card) +
      256*(back n k + loss k (pool n).card) + 2*loss k (rows n).card +
      (power L + (5/6:ℝ)^k) := by
  let m := (rows n).card
  let N := (pool n).card
  have he : N = m - 1 := size_pool n
  have hm : 0 < m := by change k ≤ N at hp; omega
  have hl : N ≤ m := by omega
  have hu : (allowed n k).card = m.descFactorial k * N.descFactorial k := by
    rw [allowed,card_product,inj_card,inj_card]
  have hn : (allowed n k).Nonempty := card_pos.mp (by
    rw [hu]
    exact Nat.mul_pos (Nat.descFactorial_pos.mpr (hp.trans hl)) (Nat.descFactorial_pos.mpr hp))
  have ha : ((univ : Finset (Odds n k)).card:ℝ) ≤ (m:ℝ)^k*m^k := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_coe,Fintype.card_fin]
    exact_mod_cast Nat.mul_le_mul_left (m^k) (Nat.pow_le_pow_left hl k)
  have hb : ((draws n k).card:ℝ) ≤ (m:ℝ)^k*m^k := by exact_mod_cast card_draws
  have hv := compare (subset_univ _) hn ha hb encode maps_encode inj_encode.injOn
    (fun t => fails leg (mask D) T t.1 t.2) (dependent D T) (fun t _ => encode_dep D T t)
  rw [hu,Nat.cast_mul] at hv
  have hd := (abs_le.mp (hv.trans (two_losses hm (by omega) hl))).1
  have hkm : k ≤ (rows n).card := hp.trans hl
  let : Nonempty ↥(rows n) := (card_pos.mp (hk.trans hkm)).to_subtype
  let : Nonempty ↥(pool n) := (card_pos.mp (hk.trans hp)).to_subtype
  have hs : signs leg (rows n) (pool n) :=
    tr_signs (jac_signs (valid_pool n) (valid_rows n) (separated n).symm)
  let f := fun t : Odds n k => ind (fails leg (mask D) T t.1 t.2)
  change -(2*loss k (rows n).card) ≤ mu f - depProb n D T at hd
  have hf : mu f ≤ 256*cost (rows n) (pool n) leg k +
      256*cost (pool n) (rows n) (tr leg) k + (power L + (5/6:ℝ)^k) := by
    rw [mu_pair]
    exact prefix_bound hs (mask D) T ht
  have h3 : cost (rows n) (pool n) leg k ≤ front n k + loss k (rows n).card :=
    cost_le _ _ (hk.trans hkm) hkm
  have h4 : cost (pool n) (rows n) (tr leg) k ≤ back n k + loss k (pool n).card :=
    cost_le _ _ (hk.trans hp) hp
  linarith

end
end Subtable

end BuyiPr08
