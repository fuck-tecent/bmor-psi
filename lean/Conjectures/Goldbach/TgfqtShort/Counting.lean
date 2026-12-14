import Conjectures.Goldbach.TgfqtShort.Regularity

/-
Uniform exceptional sets and estimates for twisted words.

We transfer nondegeneracy to finite grids, descend the equations under row
and column permutations, and obtain a bound on the number of exceptional
values independent of the field size. Character orthogonality converts the
torus estimate into a difference of two counts. The zero frequency cancels.
-/

noncomputable section
namespace TgfqtShortProof

open Finset
open scoped Classical BigOperators
open Dwork Filter Module HilbertStep
open scoped Topology

namespace Toric

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

variable {c : A → B → Option J → L} {β : J → L}
variable {E : Type} [Field E] (f : L →+* E)

def transport (f : L →+* E) (c : A → B → Option J → L) (i : A) (b : B) := f ∘ c i b

omit [Fintype A] [Fintype B] in
theorem Line.map {d : Option J → L} (h : Line α d) (f : L →+* E) :
    Line (f ∘ α) (f ∘ d) where
  zero := by simp only [Function.comp_apply,← map_sum,h.zero,map_zero]
  origin := by simp only [Function.comp_apply,← map_mul,← map_sum,h.origin]

theorem Perfect.back (h : Perfect (transport f c) (f ∘ β)) : Perfect c β := by
  refine ⟨fun i b l => (map_ne_zero f).mp (h.nz i b l),?_,?_⟩
  · rintro i X Y ⟨j,hj⟩ ⟨b,hb⟩ hx hy
    apply h.good i (f ∘ X) (f ∘ Y) ⟨j,(map_ne_zero f).mpr hj⟩ ⟨b,(map_ne_zero f).mpr hb⟩
    · intro u hu
      simp only [transport,Function.comp_apply,← map_mul,← map_sum,hx u ((map_ne_zero f).mp hu),map_zero]
    intro u hu
    simp only [transport,Function.comp_apply,← map_mul,← map_sum,hy u ((map_ne_zero f).mp hu),map_zero]
  constructor
  intro D
  obtain ⟨j,hj⟩ := D.nz
  refine h.empty.false ⟨fun i => f ∘ D.T i,fun i => f ∘ D.Y i,f ∘ D.v,⟨j,(map_ne_zero f).mpr hj⟩,
    ?_,?_,?_⟩
  · intro k; simp only [Function.comp_apply,← map_prod,D.prod]
  · intro i b hb
    simp only [transport,Function.comp_apply,← map_mul,← map_sum,← map_add,
      D.lines i b ((map_ne_zero f).mp hb),map_zero]
  intro i k
  simp only [transport,Function.comp_apply,← map_mul,← map_sum,D.cols]

omit [Fintype A] [Fintype B] [Fintype J] in
theorem tests_map :
    tests r (transport f c) (f ∘ β) = f ∘ tests r c β := by funext u;cases u <;> rfl

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

variable {c : A → B → Option J → L} {β : J → L}

theorem perfect_any [Nonempty A] (hm : 2 ≤ Fintype.card J)
    (he : Fintype.card B ≤ Fintype.card J - 1) (ha : Function.Injective α)
    (hb : ∀ j, β j ≠ 0) (hc : ∀ i b, Line α (c i b)) (hα : ∀ j, α j ∈ (algebraMap k L).range)
    (hβ : ∀ j, j ≠ r → β j ∈ (algebraMap k L).range)
    (hu : AlgebraicIndependent k (tests r c β)) : Perfect c β := by
  let f := IsScalarTower.toAlgHom k L (AlgebraicClosure L)
  let g := f.toRingHom
  have hg (z : L) (h : z ∈ (algebraMap k L).range) :
      g z ∈ (algebraMap k (AlgebraicClosure L)).range := by
    obtain ⟨a,rfl⟩ := h
    exact ⟨a,(f.commutes _).symm⟩
  apply Perfect.back g
  refine perfect (k:=k) (r:=r) hm he (g.injective.comp ha)
    (fun j => (map_ne_zero g).mpr (hb j)) (fun i b => (hc i b).map g)
    (fun j => hg _ (hα j)) (fun j hj => hg _ (hβ j hj)) ?_
  rw [tests_map]; exact hu.map' f.injective

theorem collect_prod (U : Ultrafilter M) (f : I → M → L) (s : Finset I) :
    (∏ i ∈ s, collect U (f i)) = collect U (fun m => ∏ i ∈ s, f i m) := by
  rw [← map_prod]
  exact congrArg _ (funext fun _ => Finset.prod_apply _ _ _)

theorem ev_nz (U : Ultrafilter M) (x : M → L) :
    collect U x ≠ 0 ↔ ∀ᶠ m in (U : Filter M), x m ≠ 0 := by
  rw [Ne,collect_zero,Ultrafilter.eventually_not]

theorem collect_some [Finite I] (U : Ultrafilter M) (f : M → I → L)
    (h : ∀ᶠ m in (U : Filter M), ∃ i, f m i ≠ 0) :
    ∃ i, collect U (fun m => f m i) ≠ 0 := by
  by_contra! he
  have ht : ∀ᶠ m in (U : Filter M), ∀ i, f m i = 0 :=
    eventually_all.mpr fun i => (collect_zero U _).mp (he i)
  obtain ⟨m,⟨i,hi⟩,hm⟩ := (h.and ht).exists
  exact hi (hm i)

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
variable (U : Ultrafilter M)
    (c : M → A → B → Option J → L) (β : M → J → L)

def across (U : Ultrafilter M) (z : M → I → L) (i : I) := collect U (fun m => z m i)

def data (U : Ultrafilter M) (c : M → A → B → Option J → L) (i : A) (b : B) (j : Option J) :=
  collect U (fun m => c m i b j)

theorem row_event (d : M → B → Option J → L)
    (h : RowGood (fun b j => collect U (fun m => d m b j))) :
    ∀ᶠ m in (U : Filter M), RowGood (d m) := by
  by_contra hh
  have hv := Ultrafilter.eventually_not.mpr hh
  simp only [RowGood,not_forall,not_false_eq_true] at hv
  obtain ⟨X,hX⟩ := hv.choice
  obtain ⟨Y,hY⟩ := hX.choice
  refine h (across U X) (across U Y) (collect_some U X (hY.mono fun _ h => h.1))
    (collect_some U Y (hY.mono fun _ h => h.2.1)) ?_ ?_
  · intro b hb
    simp only [across,← map_mul,collect_sum,collect_zero]
    filter_upwards [hY,(ev_nz U _).mp hb] with m hm hb'
    exact hm.2.2.1 b hb'
  intro j hj
  simp only [across,← map_mul,collect_sum,collect_zero]
  filter_upwards [hY,(ev_nz U _).mp hj] with m hm hj'
  exact hm.2.2.2.choose j hj'

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
variable (U : Ultrafilter M)
    (c : M → A → B → Option J → L) (β : M → J → L)

theorem empty_event (h : IsEmpty (Defect (data U c) (across U β))) :
    ∀ᶠ m in (U : Filter M), IsEmpty (Defect (c m) (β m)) := by
  by_contra hh
  have hv : ∀ᶠ m in (U : Filter M), Nonempty (Defect (c m) (β m)) :=
    (Ultrafilter.eventually_not.mpr hh).mono fun _ hm => not_isEmpty_iff.mp hm
  have he : ∀ᶠ m in (U : Filter M), ∃ (T : A → J → L) (Y : A → B → L) (v : J → L),
      (∃ j, v j ≠ 0) ∧ (∀ j, (∏ i, T i j) = β m j) ∧
      (∀ i b, Y i b ≠ 0 → c m i b none + ∑ j, c m i b (some j) * T i j = 0) ∧
      (∀ i j, T i j * ∑ b, c m i b (some j) * Y i b = v j) :=
    hv.mono fun m ⟨D⟩ => ⟨D.T,D.Y,D.v,D.nz,D.prod,D.lines,D.cols⟩
  obtain ⟨T,hT⟩ := he.choice
  obtain ⟨Y,hY⟩ := hT.choice
  obtain ⟨v,hv⟩ := hY.choice
  refine h.false ⟨fun i j => collect U (fun m => T m i j),
    fun i b => collect U (fun m => Y m i b),across U v,
    collect_some U v (hv.mono fun _ he => he.1),?_,?_,?_⟩
  · intro j;rw [collect_prod,across,collect_eq]
    exact hv.mono fun m he => he.2.1 j
  · intro i b hb
    simp only [data,← map_mul,collect_sum,← map_add,collect_zero]
    filter_upwards [hv,(ev_nz U _).mp hb] with m hm hb'
    exact hm.2.2.1 i b hb'
  intro i j
  simp only [data,across,← map_mul,collect_sum,collect_eq]
  exact hv.mono fun _ he => he.2.2.2 i j

theorem perfect_event (h : Perfect (data U c) (across U β)) :
    ∀ᶠ m in (U : Filter M), Perfect (c m) (β m) := by
  have hn : ∀ᶠ m in (U : Filter M), ∀ i b j, c m i b j ≠ 0 :=
    eventually_all.mpr fun i => eventually_all.mpr fun b => eventually_all.mpr fun j =>
      (ev_nz U _).mp (h.nz i b j)
  have hg : ∀ᶠ m in (U : Filter M), ∀ i, RowGood (c m i) :=
    eventually_all.mpr fun i => row_event U (fun m => c m i) (h.good i)
  filter_upwards [hn,hg,empty_event U c β h.empty] with m h1 h2 h3
  exact ⟨h1,h2,h3⟩

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
variable (U : Ultrafilter M)
    (c : M → A → B → Option J → L) (β : M → J → L)

omit [Fintype A] [Fintype B] in
theorem line_collect {a : M → J → L} (hd : ∀ m i b, Line (a m) (c m i b)) (i : A) (b : B) :
    Line (across U a) (data U c i b) where
  zero := by
    simp only [data,collect_sum,collect_zero]
    exact Eventually.of_forall fun m => (hd m i b).zero
  origin := by
    simp only [data,across,← map_mul,collect_sum,collect_eq]
    exact Eventually.of_forall fun m => (hd m i b).origin

omit [Fintype A] [Fintype B] [Fintype J] in
theorem tests_collect :
    tests r (data U c) (across U β) = across U (fun m => tests r (c m) (β m)) := by
  funext e;cases e <;> rfl

def BadParam (A B : Type) [Fintype A] [Fintype B] (r : J)
    (α β : J → L) (x : Param A B r → L) : Prop :=
  ∃ (c : A → B → Option J → L) (b : J → L), tests r c b = x ∧ (∀ i a, Line α (c i a)) ∧
    (∀ j, b j ≠ 0) ∧ (∀ j, j ≠ r → b j = β j) ∧ ¬ Perfect c b

theorem bad_collect {a b : M → J → L} {x : M → Param A B r → L}
    (h : ∀ m, BadParam A B r (a m) (b m) (x m)) :
    BadParam A B r (across U a) (across U b) (across U x) := by
  unfold BadParam at h
  choose C z hz hc hn he hp using h
  refine ⟨data U C,across U z,?_,line_collect U C hc,?_,?_,?_⟩
  · rw [tests_collect];simp only [hz]
  · exact fun j => (ev_nz U _).mpr (Eventually.of_forall fun m => hn m j)
  · intro j hj;exact collect_eq_of_all U fun m => he m _ hj
  intro H
  obtain ⟨m,hm⟩ := (perfect_event U C z H).exists
  exact hp m hm

end Table

end

/- Place the exceptional parameters in a proper algebraic set. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

open MvPolynomial

theorem barrier (A B : Type) [Fintype A] [Fintype B] [Nonempty A]
    (r : J) (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (ha : Function.Injective α) (β : J → L) :
    ∃ P : MvPolynomial (Param A B r) L, P ≠ 0 ∧ ∀ x, BadParam A B r α β x → eval x P = 0 := by
  by_contra! hn
  let S := Param A B r
  have hh (t : Tests S L) : ∃ x : S → L, BadParam A B r α β x ∧
      ∀ P ∈ t, P ≠ 0 → eval x P ≠ 0 := by
    let d := t.erase 0
    have h₀ : ∏ P ∈ d, P ≠ 0 := prod_ne_zero_iff.mpr fun _ h => (mem_erase.mp h).1
    obtain ⟨x,hb,hx⟩ := hn _ h₀
    rw [map_prod] at hx
    exact ⟨x,hb,fun P hp h => prod_ne_zero_iff.mp hx _ (mem_erase.mpr ⟨h,hp⟩)⟩
  choose x hx hv using hh
  let U := testFilter S L
  let _ : Algebra L (ultra U L) := (constantMap U (RingHom.id L)).toAlgebra
  have hi : AlgebraicIndependent L (across U x) := by
    refine collect_independent U (RingHom.id L) rfl x (fun P hp => ?_)
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ({P} : Tests S L)] with t ht
    exact hv t P (ht (mem_singleton_self _)) hp
  obtain ⟨c,b,hx',hc,hb,hβ,hp⟩ :=
    bad_collect U (a:=fun _ => α) (b:=fun _ => β) (x:=x) hx
  rw [← hx'] at hi
  exact hp (perfect_any hm he ((algebraMap L (ultra U L)).injective.comp ha) hb hc
    (fun j => ⟨α j,rfl⟩) (fun j hj => ⟨β j,(hβ j hj).symm⟩) hi)

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

namespace Coord
open MvPolynomial

variable [Fintype I]

def mix (D : I → I → L) (x : I → L) (i : I) := ∑ j, x j * D j i

def sweep (D : I → I → L) (x : Option I → L) : Option I → L
  | none => x none
  | some i => mix D (x ∘ some) i

def symbols (D : I → I → L) : Option I → MvPolynomial (Option I) L
  | none => X none
  | some i => ∑ j, X (some j) * C (D j i)

theorem sweep_eval (D : I → I → L) (P : MvPolynomial (Option I) L) (x : Option I → L) :
    eval x (bind₁ (symbols D) P) = eval (sweep D x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,map_mul,hP,bind₁_X_right]
    cases i <;> simp [symbols,sweep,map_sum,mix]

theorem sweep_surj {D : I → I → L} (h : Function.Surjective (mix D)) :
    Function.Surjective (sweep D) := by
  intro y
  obtain ⟨x,hx⟩ := h (y ∘ some)
  refine ⟨fun i => i.elim (y none) x,?_⟩
  funext i
  cases i with
  | none => rfl
  | some i => exact congrFun hx i

theorem sweep_dense (s : Option I → Set L) (hs : ∀ i, (s i).Infinite) {D : I → I → L}
    (h : Function.Surjective (mix D)) {P : MvPolynomial (Option I) L}
    (hv : ∀ x, (∀ i, x i ∈ s i) → eval (sweep D x) P = 0) :
    P = 0 := by
  have h₀ : bind₁ (symbols D) P = 0 := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    rw [sweep_eval,map_zero]
    exact hv x (fun i => hx i (Set.mem_univ i))
  have := (hs none).to_subtype
  have : Infinite L := Infinite.of_injective (Subtype.val : ↥(s none) → L) Subtype.val_injective
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,rfl⟩ := sweep_surj h y
  rw [← sweep_eval,h₀,map_zero,map_zero]
end Coord

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

namespace Coord
open Table

variable [Fintype I] (U : Ultrafilter M)

def matrix (U : Ultrafilter M) (D : M → I → I → L) (j i : I) :=
  collect U (fun m => D m j i)

theorem mix_collect (D : M → I → I → L) (x : M → I → L) :
    mix (matrix U D) (across U x) = across U (fun m => mix (D m) (x m)) := by
  funext i
  simp only [mix,matrix,across,← map_mul,collect_sum,Pi.mul_apply]

theorem sweep_collect (D : M → I → I → L) (x : M → Option I → L) :
    sweep (matrix U D) (across U x) = across U (fun m => sweep (D m) (x m)) := by
  funext i
  cases i with
  | none => rfl
  | some i => exact congrFun (mix_collect U D (fun m => x m ∘ some)) i

theorem matrix_surj (D : M → I → I → L) (h : ∀ m, Function.Surjective (mix (D m))) :
    Function.Surjective (mix (matrix U D)) := by
  intro y
  have hv (i) : ∃ f : M → L, collect U f = y i :=
    Germ.inductionOn (y i) (p:=fun z => ∃ f : M → L, collect U f = z) (fun f => ⟨f,rfl⟩)
  choose f hf using hv
  choose g hg using fun m => h m (fun i => f i m)
  refine ⟨across U g,?_⟩
  rw [mix_collect]
  funext i
  simp only [across,hg,hf]

def limitSet (U : Ultrafilter M) (s : M → Finset L) : Set (ultra U L) :=
  {z | ∃ f, (∀ m, f m ∈ s m) ∧ collect U f = z}

def omegaFilter : Ultrafilter ℕ := Ultrafilter.of atTop

theorem limit_infinite (s : ℕ → Finset L) (hs : ∀ n, n < (s n).card) :
    (limitSet omegaFilter s).Infinite := by
  have he (n : ℕ) : Nonempty (Fin (n+1) ↪ ↥(s n)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe];exact hs n)
  let g n := Classical.choice (he n)
  let f (i n : ℕ) := (g n ⟨i % (n+1),Nat.mod_lt _ (Nat.succ_pos n)⟩).val
  have hf : Function.Injective (fun i => collect omegaFilter (f i)) := by
    intro i j h
    have hi : ∀ᶠ n in (omegaFilter : Filter ℕ), max i j ≤ n :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n,hn,hv⟩ := (hi.and ((collect_eq _ _ _).mp h)).exists
    have e := congrArg Fin.val ((g n).injective (Subtype.ext hv))
    simp only [Nat.mod_eq_of_lt (show i < n+1 by omega),
      Nat.mod_eq_of_lt (show j < n+1 by omega)] at e
    exact e
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨f i,fun m => (g m _).property,rfl⟩
end Coord

end

/- Obtain a bound independent of the coefficients. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

open Coord

abbrev Slots (A B : Type) (r : J) := A × B × Core r

theorem uniform_grid (A B L : Type) [Fintype A] [Fintype B] [Nonempty A] [Field L]
    (r : J) (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1) :
    ∃ H : ℕ, ∀ α β : J → L, Function.Injective α →
      ∀ D : Slots A B r → Slots A B r → L, Function.Surjective (mix D) →
      ∀ V : Param A B r → Finset L, (∀ i, H < (V i).card) →
      ∃ x, (∀ i, x i ∈ V i) ∧ ¬ BadParam A B r α β (sweep D x) := by
  by_contra! h
  choose a b ha D hD V hV hj using h
  let U := omegaFilter
  have hi : Function.Injective (across U a) := by
    intro i j hh
    obtain ⟨n,hn⟩ := ((collect_eq U _ _).mp hh).exists
    exact ha n hn
  obtain ⟨P,hP,hp⟩ := barrier A B r hm he hi (across U b)
  let s := fun i => limitSet U (fun n => V n i)
  refine hP (sweep_dense s (fun i => limit_infinite _ (fun n => hV n i))
    (matrix_surj U D hD) ?_)
  intro x hx
  change ∀ i, ∃ f, (∀ n, f n ∈ V n i) ∧ collect U f = x i at hx
  choose f hf hf' using hx
  let y := fun n i => f i n
  have he' : across U y = x := funext hf'
  rw [← he',sweep_collect]
  exact hp _ (bad_collect U (fun n => hj n (y n) (fun i => hf i n)))

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
def invariant (σ : Equiv.Perm I) (q : ℕ) (x : I → Bar p) := ∀ i, x (σ i) = x i ^ q

def vec (i : I) : I → Bar p := Pi.single i 1

def chain (q : ℕ) (i : I) (z : Bar p) (k : ℕ) := z ^ (q^k) • vec (p:=p) ((σ^k) i)

def average (q : ℕ) (i : I) (z : Bar p) := ∑ k ∈ range (orderOf σ), chain σ q i z k

omit [Fintype I] in
theorem chain_pow (i j : I) (z : Bar p) (q k : ℕ) (hq : 1 < q) :
    (chain σ q i z k j)^q = chain σ q i z (k+1) (σ j) := by
  simp only [chain,vec,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_pow,← pow_mul,pow_succ' σ,
    Equiv.Perm.mul_apply,σ.injective.eq_iff]
  rw [← pow_succ]
  split <;> simp [show q ≠ 0 by omega]

theorem average_fixed (hd : 1 ≤ d) (i : I) (z : Ext p d (orderOf σ)) :
    invariant σ (p^d) (average σ (p^d) i z.val) := by
  intro j
  have hq : 1 < p^d := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hr : z.val ^ ((p^d)^orderOf σ) = z.val := by
    rw [← pow_mul]
    exact (mem_fqSubfield_of_pos hd (orderOf_pos σ)).mp z.property
  let f k := chain σ (p^d) i z.val k (σ j)
  have he : f (orderOf σ) = f 0 := by
    simp [f,chain,pow_orderOf_eq_one,hr]
  have hh := sum_range_succ f (orderOf σ)
  rw [sum_range_succ' f,he] at hh
  rw [average,Finset.sum_apply,Finset.sum_apply,sum_pow_char_pow]
  simp only [chain_pow _ _ _ _ _ _ hq]
  exact (add_right_cancel hh).symm
end Descent

end

/- Construct twisted fixed bases without dividing by an orbit length. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
open Polynomial

theorem separate (hd : 1 ≤ d) (f : (I → Bar p) →ₗ[Bar p] Bar p)
    (hf : ∀ x, invariant σ (p^d) x → f x = 0) (i : I) : f (vec i) = 0 := by
  let q := p^d
  let n := orderOf σ
  have hq : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega)
  have hn : 0 < n := orderOf_pos σ
  let F (k : ℕ) : (Bar p)[X] := X^(q^k) * C (f (vec ((σ^k) i)))
  let P := ∑ k ∈ range n, F k
  have he (z : Ext p d n) : P.eval z.val = 0 := by
    change evalRingHom z.val P = _
    rw [← hf _ (average_fixed σ hd i z),average,map_sum]
    rw [map_sum]
    exact sum_congr rfl fun k _ => by simp [F,chain,q,map_smul];exact mul_comm _ _
  have hdeg : P.natDegree < Fintype.card (Ext p d n) := by
    rw [card_fqSubfield p d n hd hn,pow_mul]
    change P.natDegree < q^n
    apply lt_of_le_of_lt (b:=q^(n-1))
    · apply natDegree_sum_le_of_forall_le
      intro k hk
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow,natDegree_C,add_zero]
      exact Nat.pow_le_pow_right (by omega) (by rw [mem_range] at hk;omega)
    exact pow_lt_pow_right₀ hq (by omega)
  have hP := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Subtype.val_injective he hdeg
  let g : (Bar p)[X] →+ Bar p := ⟨⟨fun Q => Q.coeff 1,Polynomial.coeff_zero _⟩,fun Q T => coeff_add Q T _⟩
  have h : g P = 0 := by rw [hP,map_zero]
  unfold P at h
  rw [map_sum,sum_eq_single_of_mem 0 (mem_range.mpr hn)] at h
  · change (F 0).coeff 1 = 0 at h
    simpa [F] using h
  intro k _ hk
  change (F k).coeff 1 = 0
  have hu : 1 ≠ q^k := (one_lt_pow₀ hq hk).ne
  unfold F
  rw [mul_comm,coeff_C_mul,coeff_X_pow,ite_eq_right hu,mul_zero]
end Descent

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
theorem span (hd : 1 ≤ d) :
    Submodule.span (Bar p) {x : I → Bar p | invariant σ (p^d) x} = ⊤ := by
  by_contra h
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  have he := separate σ hd f (fun x hx => hs (Submodule.subset_span hx))
  apply hf
  apply LinearMap.ext
  intro x
  have hx : ∑ i, x i • vec (p:=p) i = x := by
    funext i;simp [vec,Pi.single_apply]
  rw [← hx,map_sum]
  simp [map_smul,he]

theorem basis_exists (hd : 1 ≤ d) :
    ∃ b : Basis I (Bar p) (I → Bar p), ∀ j, invariant σ (p^d) (b j) := by
  obtain ⟨S,hS,hs,hi⟩ := exists_linearIndependent (Bar p) {x : I → Bar p | invariant σ (p^d) x}
  have := hi.finite
  let _ := Fintype.ofFinite S
  rw [span σ hd] at hs
  let b := Basis.mk hi (by rw [Subtype.range_coe,hs])
  have hc : Fintype.card S = Fintype.card I :=
    (finrank_eq_card_basis b).symm.trans (finrank_pi (Bar p))
  let e := Fintype.equivOfCardEq hc
  refine ⟨b.reindex e,fun j => ?_⟩
  rw [Basis.reindex_apply]
  change invariant σ (p^d) ((Basis.mk hi _) (e.symm j))
  rw [Basis.mk_apply]
  exact hS (e.symm j).property
end Descent

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
open Coord

variable {K L : Type} [Field K] [Field L]

theorem mix_repr (b : Basis I K (I → K)) (x : I → K) :
    mix b x = b.equivFun.symm x := by
  funext j
  rw [Basis.equivFun_symm_apply,Finset.sum_apply]
  rfl

theorem mix_onto (f : K →+* L) (b : Basis I K (I → K)) :
    Function.Surjective (mix (fun j i => f (b j i))) := by
  let e (i : I) : I → K := Pi.single i 1
  let u (i j : I) := b.repr (e i) j
  have hn (i k) : (∑ j, f (u i j) * f (b j k)) = f (e i k) := by
    simp only [← map_mul,← map_sum]
    have h := congrFun (b.sum_repr (e i)) k
    rw [Finset.sum_apply] at h
    exact congrArg f h
  intro x
  refine ⟨fun j => ∑ i, x i * f (u i j),?_⟩
  funext k
  simp only [mix,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,hn]
  simp [e,Pi.single_apply]

theorem shift_fixed (b : Basis I (Bar p) (I → Bar p)) (hb : ∀ j, invariant σ (p^d) (b j))
    (x : I → Bar p) (hx : ∀ j, (x j)^(p^d) = x j) :
    invariant σ (p^d) (mix b x) := by
  intro i
  simp only [mix,hb _ _,sum_pow_char_pow,mul_pow,hx]

theorem shift_invert (b : Basis I (Bar p) (I → Bar p)) (hb : ∀ j, invariant σ (p^d) (b j))
    (x : I → Bar p) (hx : invariant σ (p^d) (mix b x)) :
    ∀ j, (x j)^(p^d) = x j := by
  have he : mix b (fun j => (x j)^(p^d)) = mix b x := by
    funext i
    obtain ⟨i,rfl⟩ := σ.surjective i
    have h := hx i
    simp only [mix,hb _ _,sum_pow_char_pow,mul_pow] at h ⊢
    exact h.symm
  rw [mix_repr,mix_repr] at he
  exact congrFun (b.equivFun.symm.injective he)
end Descent

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

def prepare (r : J) (x : Slots A B r → L) (i : A) (b : B) (j : J) : L :=
  if h : j ≠ r then x (i,b,⟨j,h⟩) else 0

def close (r : J) (x : Slots A B r → L) (i : A) (b : B) (j : J) : L :=
  prepare r x i b j - if j = r then ∑ k, prepare r x i b k else 0

def form (r : J) (α : J → L) (x : Slots A B r → L) (i : A) (b : B) : Option J → L
  | none => ∑ j, α j * close r x i b j
  | some j => close r x i b j

omit [Fintype A] [Fintype B] in
theorem form_line (x : Slots A B r → L) (i : A) (b : B) :
    Line α (form r α x i b) := by
  refine ⟨?_,rfl⟩
  simp [form,close,sum_sub_distrib]

omit [Fintype A] [Fintype B] in
theorem free_slot (x : Slots A B r → L) (i : A) (b : B) (j : Core r) :
    form r α x i b (some j.val) = x (i,b,j) := by
  simp [form,close,prepare,j.property]

def extend (r : J) (β : J → L) (v : L) (j : J) := if j = r then v else β j

omit [Fintype J] in
theorem extend_ne {β : J → L} (hb : ∀ j, β j ≠ 0) {v : L} (hv : v ≠ 0) :
    ∀ j, extend r β v j ≠ 0 := fun j => by unfold extend;split <;> simp [hv,hb]

omit [Fintype A] [Fintype B] in
theorem form_tests (x : Slots A B r → L) (β : J → L) (v : L) :
    tests r (form r α x) (extend r β v) = fun i => i.elim v x := by
  funext e
  rcases e with _|⟨i,b,j⟩
  · simp [tests,extend]
  exact free_slot (α:=α) x i b j

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Descent Coord

variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) (hr : τ r = r)

def tailPerm (hr : τ r = r) : Equiv.Perm (Core r) where
  toFun j := ⟨τ j.val,fun h => j.property (τ.injective (h.trans hr.symm))⟩
  invFun j := ⟨τ.symm j.val,fun h => j.property ((τ.symm_apply_eq.mp h).trans hr)⟩
  left_inv _ := Subtype.ext (τ.symm_apply_apply _)
  right_inv _ := Subtype.ext (τ.apply_symm_apply _)

def slotPerm (B : Type) (hr : τ r = r) : Equiv.Perm (Slots A B r) :=
  Equiv.prodCongr σ (Equiv.prodCongr (Equiv.refl B) (tailPerm τ hr))

def follows (σ : Equiv.Perm A) (τ : Equiv.Perm J) (q : ℕ)
    (c : A → B → Option J → Bar p) :=
  ∀ i b j, c (σ i) b (Option.map τ j) = c i b j ^ q

variable {d : ℕ} (x : Slots A B r → Bar p)
    (hx : invariant (slotPerm σ τ B hr) (p^d) x)

omit [Fintype A] [Fintype B] [Fintype J] in
include hx in
theorem prepare_turn (i : A) (b : B) (j : J) :
    prepare r x (σ i) b (τ j) = prepare r x i b j ^ (p^d) := by
  by_cases h : j = r
  · subst j;simp [prepare,hr,zero_pow (show p^d ≠ 0 from pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hn : τ j ≠ r := by rw [← hr];exact τ.injective.ne h
  rw [prepare,dite_eq_left hn,prepare,dite_eq_left h]
  exact hx (i,b,⟨j,h⟩)

omit [Fintype A] [Fintype B] in
include hx in
theorem close_turn (i : A) (b : B) (j : J) :
    close r x (σ i) b (τ j) = close r x i b j ^ (p^d) := by
  have he : τ j = r ↔ j = r := (show τ j = r ↔ τ j = τ r by rw [hr]).trans τ.injective.eq_iff
  rw [close,close,prepare_turn σ τ hr x hx,he,sub_pow_char_pow]
  by_cases h : j = r
  · rw [ite_eq_left h,ite_eq_left h,← Equiv.sum_comp τ (prepare r x (σ i) b),sum_pow_char_pow]
    exact congrArg _ (sum_congr rfl fun k _ => prepare_turn σ τ hr x hx i b k)
  simp [h,zero_pow (show p^d ≠ 0 from pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

omit [Fintype A] [Fintype B] in
include hx in
theorem form_turn {a : J → Bar p} (ha : invariant τ (p^d) a) :
    follows σ τ (p^d) (form r a x) := by
  rintro i b (_|j)
  · change (∑ j, a j * close r x (σ i) b j) = (∑ j, a j * close r x i b j)^(p^d)
    rw [← Equiv.sum_comp τ (fun j => a j * close r x (σ i) b j),sum_pow_char_pow]
    exact sum_congr rfl fun j _ => by rw [ha,close_turn σ τ hr x hx,mul_pow]
  exact close_turn σ τ hr x hx i b j

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}
open Descent Coord

variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) (hr : τ r = r)

variable (f : Bar p →+* L) (q : ℕ) (a b : J → Bar p)

def Eligible (B : Type) [Fintype B] (f : Bar p →+* L) (σ : Equiv.Perm A) (τ : Equiv.Perm J)
    (q : ℕ) (a b : J → Bar p) :=
  ∃ c : A → B → Option J → Bar p,
    (∀ i j, Line a (c i j)) ∧ follows σ τ q c ∧ Perfect (transport f c) (f ∘ b)

variable {d : ℕ}

omit [Fintype A] [Fintype B] [Fintype J] in
theorem mix_map [Fintype I] (D : I → I → Bar p) (x : I → Bar p) :
    mix (fun j i => f (D j i)) (f ∘ x) = f ∘ mix D x := by
  funext i
  simp only [Function.comp_apply,mix,map_sum,map_mul]

include hr in
theorem miss_of_bad (x : Slots A B r → Bar p) (v : Bar p) (hv : v ≠ 0)
    (ha : invariant τ (p^d) a) (hb : ∀ j, b j ≠ 0)
    (hx : invariant (slotPerm σ τ B hr) (p^d) x)
    (he : ¬ Eligible B f σ τ (p^d) a (extend r b v)) :
    BadParam A B r (f ∘ a) (f ∘ b) (fun i => i.elim (f v) (f ∘ x)) := by
  refine ⟨transport f (form r a x),f ∘ extend r b v,?_,fun i j => (form_line _ i j).map _,
    fun j => (map_ne_zero f).mpr (extend_ne hb hv j),?_,
    fun h => he ⟨_,fun _ _ => form_line _ _ _,form_turn σ τ hr x hx ha,h⟩⟩
  · rw [tests_map,form_tests];funext i;cases i <;> rfl
  intro j hj; simp [extend,hj]

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

open Coord

theorem grid_field (A B : Type) [Fintype A] [Fintype B] [Nonempty A]
    (r : J) (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (f : Bar p →+* L) : ∃ H : ℕ, ∀ a b : J → Bar p, Function.Injective a →
        ∀ D : Basis (Slots A B r) (Bar p) (Slots A B r → Bar p), ∀ V W : Finset (Bar p),
        H < V.card → H < W.card →
        ∃ (v : Bar p) (x : Slots A B r → Bar p), v ∈ V ∧ (∀ i, x i ∈ W) ∧
        ¬ BadParam A B r (f ∘ a) (f ∘ b) (fun i => i.elim (f v) (f ∘ mix D x)) := by
  obtain ⟨H,hH⟩ := uniform_grid A B L r hm he
  refine ⟨H,fun a b ha D V W hv hw => ?_⟩
  let e : Bar p ↪ L := ⟨f,f.injective⟩
  let s : Param A B r → Finset L := fun i => i.elim (V.map e) (fun _ => W.map e)
  have hs (i) : H < (s i).card := by
    cases i <;> simp [s,hv,hw]
  obtain ⟨y,hy,hb⟩ := hH (f ∘ a) (f ∘ b) (f.injective.comp ha) _ (Descent.mix_onto f D) s hs
  obtain ⟨v,hv',he⟩ := mem_map.mp (show y none ∈ V.map e from hy none)
  have h (i) : ∃ z ∈ W, f z = y (some i) :=
    mem_map.mp (show y (some i) ∈ W.map e from hy (some i))
  choose x hx he' using h
  refine ⟨v,x,hv',hx,?_⟩
  have ht : (fun i : Param A B r => i.elim (f v) (f ∘ mix D x)) =
      sweep (fun j i => f (D j i)) y := by
    funext i
    rcases i with _|i
    · exact he
    change (f ∘ mix D x) i = mix (fun j i => f (D j i)) (y ∘ some) i
    rw [← mix_map f D x,show f ∘ x = y ∘ some from funext he']
  rw [ht]
  exact hb

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

open Descent Coord

def ExcludedBound (B : Type) [Fintype B] (f : Bar p →+* L) (σ : Equiv.Perm A)
    (r : J) (H : ℕ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (τ : Equiv.Perm J), τ r = r →
  ∀ (a b : J → Bar p), Function.Injective a → invariant τ (p^d) a → (∀ j, b j ≠ 0) →
  ∀ V : Finset (Bar p), V.card ≤ p^d → (∀ v ∈ V, v ≠ 0) →
    (∀ v ∈ V, ¬ Eligible B f σ τ (p^d) a (extend r b v)) → V.card ≤ H

theorem few_excluded [Nonempty A] (B : Type) [Fintype B] (r : J)
    (hm : 2 ≤ Fintype.card J) (he : Fintype.card B ≤ Fintype.card J - 1)
    (f : Bar p →+* L) (σ : Equiv.Perm A) :
    ∃ H : ℕ, ExcludedBound B f σ r H := by
  obtain ⟨H,hH⟩ := grid_field A B r hm he f
  refine ⟨H,?_⟩
  intro d hd τ hr a b ha ht hb V hV hne hno
  by_contra! hv
  obtain ⟨D,hD⟩ := basis_exists (p:=p) (slotPerm σ τ B hr) hd
  let e : Ext p d 1 ↪ Bar p := ⟨Subtype.val,Subtype.val_injective⟩
  let W := univ.map e
  have hw : H < W.card := by
    unfold W
    rw [card_map,card_univ,card_fqSubfield _ _ _ hd le_rfl,mul_one]
    exact hv.trans_le hV
  obtain ⟨v,x,hmv,hx,hn⟩ := hH _ b ha D V W hv hw
  have he (i) : x i ^ (p^d) = x i := by
    obtain ⟨a,_,he⟩ := mem_map.mp (hx i)
    rw [← he]
    change a.val ^ (p^d) = a.val
    simpa only [mul_one] using (mem_fqSubfield_of_pos hd (le_refl 1)).mp a.property
  exact hn (miss_of_bad σ τ hr f a b _ v (hne _ hmv) ht hb
    (shift_fixed _ D hD x he) (hno _ hmv))

end Table

end

/- Find a twisted point with the specified products. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Fibre
variable {A : Type} [Fintype A] [Fintype J]
variable {L : Type} [Field L]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) {q : ℕ}
def pile (o : A) (b : J → L) (i : A) (j : J) := if i = o then b j else 1

omit [Fintype J] in
theorem pile_prod (o : A) (b : J → L) (j : J) : (∏ i, pile o b i j) = b j := by
  simp [pile]

omit [Fintype J] in
theorem solve_root [IsAlgClosed L] (o : A) {n : ℕ} (hn : 0 < n)
    (z : A → J → L) (hz : ∀ j, (∏ i, z i j) = 1) :
    ∃ w : A → J → L, (∀ i j, w i j ^ n = z i j) ∧ (∀ j, (∏ i, w i j) = 1) := by
  choose v hv using (fun i j => IsAlgClosed.exists_pow_nat_eq (z i j) hn)
  let b j := ∏ i, v i j
  have he (j) : b j ^ n = 1 := by simp [b,← prod_pow,hv,hz]
  refine ⟨fun i j => v i j / pile o b i j,?_,?_⟩
  · intro i j
    rw [div_pow,hv]
    unfold pile;split <;> simp [he]
  intro j
  have hnz : b j ≠ 0 := fun h => one_ne_zero ((he j).symm.trans (by rw [h,zero_pow hn.ne']))
  rw [prod_div_distrib,pile_prod]
  exact div_self hnz

def block (σ : Equiv.Perm A) (τ : Equiv.Perm J) (q : ℕ) (w : A → J → L)
    (i : A) (j : J) (k : ℕ) :=
  w ((σ.symm ^ k) i) ((τ.symm ^ k) j) ^ (q^k)

def telescope (q h : ℕ) (w : A → J → L) (i : A) (j : J) :=
  ∏ k ∈ range h, block σ τ q w i j k

omit [Fintype A] [Fintype J] in
theorem block_step (q : ℕ) (w : A → J → L) (i : A) (j : J) (k : ℕ) :
    block σ τ q w (σ i) (τ j) (k+1) = (block σ τ q w i j k)^q := by
  rw [block,block,pow_succ σ.symm,pow_succ τ.symm,Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,pow_succ,pow_mul]
end Fibre

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Fibre
variable {A : Type} [Fintype A] [Fintype J]
variable {L : Type} [Field L]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) {q : ℕ}
omit [Fintype J] in
theorem tel_prod (q h : ℕ) {w : A → J → L} (hw : ∀ j, (∏ i, w i j) = 1)
    (j : J) : (∏ i, telescope σ τ q h w i j) = 1 := by
  unfold telescope
  rw [Finset.prod_comm]
  refine prod_eq_one fun k _ => ?_
  unfold block
  rw [prod_pow,Equiv.prod_comp (σ.symm ^ k)
    (fun i => w i ((τ.symm^k) j)),hw,one_pow]

omit [Fintype A] [Fintype J] in
theorem tel_step {h : ℕ} (hσ : σ.symm^h = 1) (hτ : τ.symm^h = 1)
    (hq : 1 < q) (w : A → J → L) (hw : ∀ i j, w i j ≠ 0) (i : A) (j : J) :
    telescope σ τ q h w (σ i) (τ j) * w (σ i) (τ j) ^ (q^h-1) =
      telescope σ τ q h w i j ^ q := by
  have hv := prod_range_succ (block σ τ q w (σ i) (τ j)) h
  rw [prod_range_succ'] at hv
  simp only [block_step,prod_pow] at hv
  have hh : block σ τ q w (σ i) (τ j) h =
      w (σ i) (τ j) ^ (q^h-1) * w (σ i) (τ j) := by
    rw [block,hσ,hτ,← pow_succ,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
    rfl
  have hu : block σ τ q w (σ i) (τ j) 0 = w (σ i) (τ j) := by simp [block]
  rw [hu,hh,← mul_assoc] at hv
  exact (mul_right_cancel₀ (hw _ _) hv).symm

def rotates (σ : Equiv.Perm A) (τ : Equiv.Perm J) (q : ℕ) (t : A → J → L) :=
  ∀ i j, t (σ i) (τ j) = (t i j)^q

structure Valid (σ : Equiv.Perm A) (τ : Equiv.Perm J) (q : ℕ) (b : J → L)
    (t : A → J → L) : Prop where
  move : rotates σ τ q t
  prod : ∀ j, (∏ i, t i j) = b j
end Fibre

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Fibre
variable {A : Type} [Fintype A] [Fintype J]
variable {L : Type} [Field L]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) {q : ℕ}
omit [Fintype J] in
theorem Valid.nz {t : A → J → L} {b : J → L} (ht : Valid σ τ q b t)
    (hb : ∀ j, b j ≠ 0) (i : A) (j : J) : t i j ≠ 0 :=
  prod_ne_zero_iff.mp ((ht.prod j).symm ▸ hb j) i (mem_univ _)

theorem exists_point [IsAlgClosed L] (o : A) (hq : 1 < q)
    {b : J → L} (hb : ∀ j, b j ≠ 0) (h : ∀ j, b (τ j) = b j ^ q) :
    ∃ t, Valid σ τ q b t := by
  let n := orderOf σ.symm * orderOf τ.symm
  have hn : 0 < n := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  have hσ : σ.symm ^ n = 1 := by unfold n;rw [pow_mul,pow_orderOf_eq_one,one_pow]
  have hτ : τ.symm ^ n = 1 := by unfold n;rw [Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  let t := pile o b
  let z := fun i j => t i j / t (σ.symm i) (τ.symm j)^q
  have hz (j) : (∏ i, z i j) = 1 := by
    unfold z t
    rw [prod_div_distrib,pile_prod,prod_pow,
      Equiv.prod_comp σ.symm (fun i => pile o b i (τ.symm j)),pile_prod,
      ← h,Equiv.apply_symm_apply,div_self (hb j)]
  obtain ⟨w,hw,hw'⟩ := solve_root o (Nat.sub_pos_of_lt (one_lt_pow₀ hq hn.ne')) z hz
  have hne (i j) : w i j ≠ 0 := prod_ne_zero_iff.mp
    ((hw' j).symm ▸ one_ne_zero) i (mem_univ _)
  refine ⟨fun i j => t i j * telescope σ τ q n w i j,?_,?_⟩
  · intro i j
    have ht : t i j ≠ 0 := by unfold t pile; split <;> simp [hb]
    have hu : w (σ i) (τ j) ^ (q^n-1) * t i j ^ q = t (σ i) (τ j) := by
      rw [hw];simp only [z,Equiv.symm_apply_apply,div_mul_cancel₀ _ (pow_ne_zero _ ht)]
    dsimp only
    rw [mul_pow,← tel_step σ τ hσ hτ hq w hne i j,← hu]
    ring
  · intro j
    rw [prod_mul_distrib,tel_prod σ τ q n hw',mul_one]
    exact pile_prod _ _ _
end Fibre

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
open Coord

def space (p d : ℕ) [Fact p.Prime] : AddSubgroup (I → Bar p) := by
  refine ⟨⟨⟨{x | invariant σ (p^d) x},?_⟩,?_⟩,?_⟩
  · intro x y hx hy i
    change x (σ i)+y (σ i) = (x i + y i)^(p^d)
    rw [hx i,hy i,add_pow_char_pow]
  · intro i; simp [zero_pow (show p^d ≠ 0 from pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  · intro x hx i
    change -x (σ i) = (-x i)^(p^d)
    rw [hx i]
    exact (map_neg (iterateFrobenius (Bar p) p d) (x i)).symm

abbrev V (p d : ℕ) [Fact p.Prime] := ↥(space σ p d)

theorem fixed_std (hd : 1 ≤ d) {x : Bar p} :
    x ∈ FqSubfield p d 1 ↔ x ^ (p^d) = x := by
  simpa only [mul_one] using (mem_fqSubfield_of_pos (p:=p) (x:=x) hd (le_refl 1))

theorem std_card (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) : Fintype.card (Ext p d 1) = p^d := by
  rw [card_fqSubfield p d 1 hd le_rfl,mul_one]

theorem exists_equiv (p : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    Nonempty ((I → Ext p d 1) ≃ V σ p d) := by
  obtain ⟨b,hb⟩ := basis_exists (p:=p) σ hd
  let u (x : I → Ext p d 1) (i : I) := (x i).val
  let f (x : I → Ext p d 1) : V σ p d :=
    ⟨mix b (u x),shift_fixed σ b hb _ (fun i => (fixed_std hd).mp (x i).property)⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro x y he
    have hh : mix b (u x) = mix b (u y) := congrArg Subtype.val he
    rw [mix_repr,mix_repr] at hh
    exact funext fun i => Subtype.ext (congrFun (b.equivFun.symm.injective hh) i)
  intro z
  let x := b.equivFun z.val
  have hx : mix b x = z.val := by rw [mix_repr];exact b.equivFun.symm_apply_apply _
  have h : invariant σ (p^d) (mix b x) := hx.symm ▸ z.property
  exact ⟨fun i => ⟨x i,(fixed_std hd).mpr (shift_invert σ b hb x h i)⟩,Subtype.ext hx⟩
end Descent

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
instance fintypeV (p d : ℕ) [Fact p.Prime] [NeZero d] : Fintype (V σ p d) :=
  Fintype.ofEquiv (I → Ext p d 1) (Classical.choice (exists_equiv σ p (NeZero.pos d)))

theorem card_V (p d : ℕ) [Fact p.Prime] [NeZero d] :
    Fintype.card (V σ p d) = (p^d) ^ Fintype.card I := by
  rw [← Fintype.card_congr (Classical.choice (exists_equiv σ p (NeZero.pos d))),
    Fintype.card_fun,std_card _ (NeZero.pos d)]

omit [Fintype I] in
theorem move (x : V σ p d) (i : I) : x.val (σ i) = (x.val i) ^ (p^d) := x.property i

def reaches (σ : Equiv.Perm I) := ∀ i j, ∃ k : ℕ, (σ ^ k) i = j

abbrev OpenV (p d : ℕ) [Fact p.Prime] := {v : V σ p d // v ≠ 0}

omit [Fintype I] in
theorem all_ne (hσ : reaches σ) (x : OpenV σ p d) (i : I) : x.val.val i ≠ 0 := by
  intro hi
  have he (k : ℕ) : x.val.val ((σ^k) i) = 0 := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,move,ih,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  apply x.property
  apply Subtype.ext
  funext j
  obtain ⟨k,rfl⟩ := hσ i j
  exact he k
end Descent

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Fibre
variable {A : Type} [Fintype A] [Fintype J]
variable {L : Type} [Field L]
variable (σ : Equiv.Perm A) (τ : Equiv.Perm J) {q : ℕ}
open Descent

variable {d : ℕ} {b t : J → Bar p}

abbrev Pts (d : ℕ) (b : J → Bar p) := {x : A → J → Bar p // Valid σ τ (p^d) b x}

instance points_fintype (d : ℕ) [NeZero d] (b : J → Bar p) :
    Fintype (Pts σ τ d b) :=
  Fintype.ofInjective (fun x : Pts σ τ d b =>
    (⟨fun ij => x.val ij.1 ij.2,fun ij => x.property.move ij.1 ij.2⟩ :
      V (Equiv.prodCongr σ τ) p d)) (by
      intro x y h
      exact Subtype.ext (funext fun i => funext fun j =>
        congrFun (congrArg Subtype.val h) (i,j)))

omit [Fintype J] in
theorem normal (u : Pts σ τ d b) (v : Pts σ τ d t) (ht : ∀ j, t j ≠ 0)
    (x : Pts σ τ d t) :
    Valid σ τ (p^d) b (fun i j => x.val i j / v.val i j * u.val i j) := by
  constructor
  · intro i j
    dsimp only
    rw [x.property.move,v.property.move,u.property.move,mul_pow,div_pow]
  · intro j
    rw [prod_mul_distrib,prod_div_distrib,x.property.prod,v.property.prod,
      u.property.prod,div_self (ht j),one_mul]

omit [Fintype J] in
def fibreEquiv (u : Pts σ τ d b) (v : Pts σ τ d t) (hb : ∀ j, b j ≠ 0)
    (ht : ∀ j, t j ≠ 0) : Pts σ τ d b ≃ Pts σ τ d t where
  toFun x := ⟨_,normal σ τ v u hb x⟩
  invFun x := ⟨_,normal σ τ u v ht x⟩
  left_inv x := by
    apply Subtype.ext;funext i j
    exact (congrArg (· * u.val i j) (mul_div_cancel_right₀ _ (v.property.nz σ τ ht i j))).trans
      (div_mul_cancel₀ _ (u.property.nz σ τ hb i j))
  right_inv x := by
    apply Subtype.ext;funext i j
    exact (congrArg (· * v.val i j) (mul_div_cancel_right₀ _ (u.property.nz σ τ hb i j))).trans
      (div_mul_cancel₀ _ (v.property.nz σ τ ht i j))

theorem points_ex (o : A) (hd : 1 ≤ d) (h : invariant τ (p^d) b)
    (hb : ∀ j, b j ≠ 0) : Nonempty (Pts σ τ d b) :=
  let ⟨x,hx⟩ := exists_point σ τ o
    (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega : d ≠ 0)) hb h
  ⟨⟨x,hx⟩⟩
end Fibre

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
abbrev LatticePoint (o : A) (B : Type) [Fintype B] [Nonempty B] (σ : Equiv.Perm A)
    (τ : Equiv.Perm J) (p d : ℕ) [Fact p.Prime] :=
  {z : AddChar (Axis o B J → ℤ) (Bar p) // (spin (B:=B) o σ τ).twisted (p^d) z}

variable {o σ τ}
variable (z : LatticePoint o B σ τ p d)

theorem row_turn (i : A) (b : B) :
    z.val (row o (σ i,b)) = z.val (row o (i,b)) ^ (p^d) := by
  have h : z.val (act o σ τ (row o (σ i,b))) ^ (p^d) = z.val (row o (σ i,b)) :=
    z.property _
  rw [act_row,Equiv.symm_apply_apply] at h
  exact h.symm

theorem col_turn (i : A) (j : J) :
    z.val (col o (σ i) (τ j)) = z.val (col o i j) ^ (p^d) := by
  have h : z.val (act o σ τ (col o (σ i) (τ j))) ^ (p^d) = z.val (col o (σ i) (τ j)) :=
    z.property _
  rw [act_col,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
  exact h.symm

omit [Fintype B] [Fintype J] [Nonempty B] in
theorem col_product {L : Type} [Field L] (z : AddChar (Axis o B J → ℤ) L) (j : J) :
    ∏ i, z (col o i j) = 1 := by rw [← basis_sum,sum_col,AddChar.map_zero_eq_one]

def translate (t : Pts σ τ d β) : Pts σ τ d β where
  val i j := t.val i j * z.val (col o i j)
  property := by
    constructor
    · intro i j
      dsimp only
      rw [t.property.move,col_turn,mul_pow]
    intro j
    rw [prod_mul_distrib,t.property.prod,col_product,mul_one]

def weights (b : B) : OpenV σ p d :=
  ⟨⟨fun i => z.val (row o (i,b)),fun i => row_turn z i b⟩,fun he =>
    char_nz z.val _ (congrFun (congrArg Subtype.val he) o)⟩

def pointMap (t : Pts σ τ d β) (w : LatticePoint o B σ τ p d) :
    Pts σ τ d β × (B → OpenV σ p d) := (translate w t,weights w)
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (x : Pts σ τ d β) (y : B → OpenV σ p d)
variable {o σ τ} (z : AddChar (Axis o B J → ℤ) (Bar p))

omit [Fintype B] [Fintype J] [Nonempty B] in
theorem complete_col (j : J) (f : A → Bar p) (hp : ∏ i, f i = 1)
    (hc : ∀ i, i ≠ o → z (col o i j) = f i) :
    z (col o o j) = f o := by
  have hu := (col_product z j).trans hp.symm
  rw [← mul_prod_erase _ _ (mem_univ o),
    ← mul_prod_erase _ f (mem_univ o)] at hu
  have hh : ∏ i ∈ univ.erase o, f i ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mp (hp.symm ▸ one_ne_zero) i (mem_univ _)
  have he : (∏ i ∈ univ.erase o, z (col o i j)) = ∏ i ∈ univ.erase o, f i :=
    prod_congr rfl fun i hi => hc i (mem_erase.mp hi).1
  rw [he] at hu
  exact mul_right_cancel₀ hh hu

theorem twisted_of_axis
    (hr : ∀ i b, z (row o (σ i,b)) = z (row o (i,b))^(p^d))
    (hc : ∀ i j, z (col o (σ i) (τ j)) = z (col o i j)^(p^d)) :
    (spin o σ τ (B:=B)).twisted (p^d) z := by
  have hx (i : Axis o B J) :
      z (act o σ τ (singleZ i)) ^ (p^d) = z (singleZ i) := by
    rcases i with ⟨i,b⟩|⟨i,j⟩
    · rw [act_single,moved,← hr,Equiv.apply_symm_apply];rfl
    rw [act_single,moved,← hc,Equiv.apply_symm_apply,Equiv.apply_symm_apply,col_single]
  intro m
  change z (act o σ τ m) ^ (p^d) = z m
  conv_lhs => rw [← z_expansion m,map_sum,basis_sum,← prod_pow]
  rw [char_expansion z m]
  refine prod_congr rfl fun i _ => ?_
  rw [map_zsmul,AddChar.map_zsmul_eq_zpow,← zpow_natCast,← zpow_mul,mul_comm,
    zpow_mul,zpow_natCast,hx]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
include hs hb in
theorem point_map_surj :
    Function.Surjective (pointMap (o:=o) (B:=B) t) := by
  rintro ⟨x,y⟩
  let z₀ : Axis o B J → (Bar p)ˣ := Sum.elim
    (fun a => Units.mk0 ((y a.2).val.val a.1) (all_ne σ hs _ _))
    (fun a => Units.mk0 (x.val a.1.val a.2 / t.val a.1.val a.2)
      (div_ne_zero (x.property.nz σ τ hb _ _) (t.property.nz σ τ hb _ _)))
  let z := monom z₀
  have hr (i b) : z (row o (i,b)) = (y b).val.val i :=
    monom_single z₀ (.inl (i,b))
  have hc (i j) : z (col o i j) = x.val i j / t.val i j := by
    have H (k : A) (hk : k ≠ o) : z (col o k j) = x.val k j / t.val k j := by
      rw [col_single o (⟨k,hk⟩ : Core o)]
      exact monom_single z₀ _
    by_cases hi : i = o
    · subst i
      exact complete_col z j (fun k => x.val k j / t.val k j) (by
        rw [prod_div_distrib,x.property.prod,t.property.prod,div_self (hb j)]) H
    exact H i hi
  have ht : (spin o σ τ (B:=B)).twisted (p^d) z := by
    apply twisted_of_axis z
    · intro i b;rw [hr,hr,move]
    intro i j;rw [hc,hc,x.property.move,t.property.move,div_pow]
  refine ⟨⟨z,ht⟩,Prod.ext (Subtype.ext ?_) ?_⟩
  · funext i j
    change t.val i j * z (col o i j) = x.val i j
    rw [hc,mul_div_cancel₀ _ (t.property.nz σ τ hb _ _)]
  exact funext fun b => Subtype.ext (Subtype.ext (funext fun i => hr i b))

include hb in
theorem point_map_inj : Function.Injective (pointMap (o:=o) (B:=B) t) := by
  intro z w h
  have hh : translate z t = translate w t := congrArg Prod.fst h
  have he : weights z = weights w := congrArg Prod.snd h
  have hc (i j) : z.val (col o i j) = w.val (col o i j) :=
    mul_left_cancel₀ (t.property.nz σ τ hb i j)
      (congrFun (congrFun (congrArg Subtype.val hh) i) j)
  have hr (i b) : z.val (row o (i,b)) = w.val (row o (i,b)) :=
    congrFun (congrArg (fun v : OpenV σ p d => v.val.val) (congrFun he b)) i
  apply Subtype.ext
  apply AddChar.ext
  intro m
  rw [char_expansion z.val,char_expansion w.val]
  refine prod_congr rfl ?_
  rintro (⟨i,b⟩|⟨i,j⟩) _
  · exact congrArg (· ^ _) (hr i b)
  rw [← col_single,hc]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {S : Type} [Fintype I] [Fintype S] {d : ℕ} {F : Fan I S}

def charAt (ι : ℂ_[p] ≃+* ℂ) (d : ℕ) (z : Bar p) : ℂ :=
  if hz : z ∈ FqSubfield p d 1 then ι (phaseChar p d 1 ⟨z,hz⟩) else 0

theorem charAt_val (ι : ℂ_[p] ≃+* ℂ) (x : Ext p d 1) :
    charAt ι d x.val = Spin.castPhase ι d 1 x := by
  rw [charAt,dite_eq_left x.property];rfl

namespace Spin
variable (R : Spin F) (b : S → Bar p) (ι : ℂ_[p] ≃+* ℂ)

def rawSum (ψ : Bar p → ℂ) (q : ℕ) : ℂ := ∑ᶠ x : R.Points p q, ψ (∑ e, R.strand b x e)

theorem raw_eq (hd : 1 ≤ d) (h : R.valid b (p^(d*1))) :
    R.rawSum b (charAt ι d) (p^d) = ι (R.phaseSum b hd (le_refl 1) h) := by
  let _ := R.enumerate ι (Nat.mul_pos hd (le_refl 1))
  conv_lhs => arg 4;arg 2;rw [← Nat.mul_one d]
  rw [rawSum,phaseSum,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,map_sum]
  exact sum_congr rfl fun x _ => charAt_val ι (R.phasePt b hd (le_refl 1) h x)

theorem raw_bound [Nonempty S] (hd : 1 ≤ d) (h : R.valid b (p^d)) (ho : Odd p)
    (hu : F.unimod) (hi : Function.Injective F.ray) (hb : ∀ e, b e ≠ 0)
    (hn : F.ND (padicResidueLift p ∘ b)) {a : I → S} (ha : F.marking (p:=p) a) :
    ‖R.rawSum b (charAt ι d) (p^d)‖ ≤
      F.bound * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card I := by
  have h' : R.valid b (p^(d*1)) := by rwa [Nat.mul_one]
  rw [← Fan.res_map] at hn
  rw [R.raw_eq b ι hd h']
  have he := R.bound b ι hd (le_refl 1) h' ho hu hi hb hn ha
  rwa [Nat.mul_one d] at he
end Spin

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)

def evalLine (c : A → B → Option J → Bar p) (x : A → J → Bar p) (b : B) (i : A) :=
  c i b none + ∑ j, c i b (some j) * x i j

def pairing (c : A → B → Option J → Bar p) (x : A → J → Bar p) (y : B → V σ p d) :=
  ∑ b, ∑ i, (y b).val i * evalLine c x b i

theorem shift_coef (h : follows σ τ (p^d) c) :
    (spin o σ τ).valid (coef c t.val) (p^d) := by
  rintro ⟨⟨i,b⟩,l⟩
  change (c (σ.symm i) b (Option.map τ.symm l) *
    damp t.val (σ.symm i) (Option.map τ.symm l))^(p^d) = c i b l * damp t.val i l
  have he (k : Option J) := h (σ.symm i) b k
  have ht (j : J) := t.property.move (σ.symm i) (τ.symm j)
  rw [mul_pow,← he,Equiv.apply_symm_apply]
  rcases l with _|j
  · simp [damp]
  · simp only [Equiv.apply_symm_apply] at ht
    simp [damp,ht]

omit [Fintype B] [Nonempty B] in
theorem shift_line (h : follows σ τ (p^d) c) (b : B) :
    invariant σ (p^d) (evalLine c t.val b) := by
  intro i
  have hx (j) : c (σ i) b (some (τ j)) = c i b (some j)^(p^d) := h i b (some j)
  have hy : c (σ i) b none = c i b none^(p^d) := h i b none
  rw [evalLine,evalLine,hy,add_pow_char_pow,sum_pow_char_pow,
    ← Equiv.sum_comp τ (fun j => c (σ i) b (some j) * t.val (σ i) j)]
  simp only [hx,mul_pow,t.property.move _ _]

theorem isolated (z : LatticePoint o B σ τ p d) (i : A) (b : B) :
    (∑ j, coef c t.val ((i,b),j) * z.val (term o ((i,b),j))) =
      (weights z b).val.val i * evalLine c (translate z t).val b i := by
  rw [Fintype.sum_option,evalLine,mul_add,mul_sum]
  change _ = z.val (row o (i,b)) * _ + _
  congr 1
  · rw [pick_row,coef,damp,mul_one,mul_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [coef,term,AddChar.map_add_eq_mul]
  change c i b (some j) * t.val i j * (z.val (row o (i,b)) * z.val (col o i j)) =
    z.val (row o (i,b)) * (c i b (some j) * (t.val i j * z.val (col o i j)))
  ring
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)

def correspondence (o : A) (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ) :
    (spin (B:=B) o σ τ).Points p (p^d) ≃ Pts σ τ d β × (B → OpenV σ p d) :=
  ((spin o σ τ).torusEquiv p (p^d)).trans
    (Equiv.ofBijective (pointMap t)
      ⟨point_map_inj o σ τ t hb,point_map_surj o σ τ t hb hs⟩)

theorem correspondence_phase (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
    (x : (spin (B:=B) o σ τ).Points p (p^d)) :
    let e := correspondence (B:=B) σ τ o t hb hs x
    ∑ j, (spin o σ τ).strand (coef c t.val) x j =
      pairing σ c e.1.val (fun b => (e.2 b).val) := by
  let z : LatticePoint o B σ τ p d := (spin o σ τ).torusEquiv _ _ x
  change (∑ j, coef c t.val j * z.val (term o j)) =
    ∑ b, ∑ i, (weights z b).val.val i * evalLine c (translate z t).val b i
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => isolated o σ τ t c z i b

def openSum [DecidableEq B] (c : A → B → Option J → Bar p)
    (β : J → Bar p) (d : ℕ) [NeZero d] (ψ : Bar p → ℂ) :=
  ∑ x : Pts σ τ d β, ∑ y : B → OpenV σ p d,
    ψ (pairing σ c x.val (fun b => (y b).val))

include hb hs in
theorem as_open [DecidableEq B] [NeZero d] (ι : ℂ_[p] ≃+* ℂ) (ψ : Bar p → ℂ) :
    (spin o σ τ).rawSum (coef c t.val) ψ (p^d) = openSum σ τ c β d ψ := by
  let _ := (spin (B:=B) o σ τ).enumerate ι (NeZero.pos d)
  rw [Spin.rawSum,finsum_eq_sum_of_fintype,openSum,← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (correspondence σ τ o t hb hs) _ _ fun x =>
    congrArg ψ (correspondence_phase o σ τ t c hb hs x)
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J] [Nonempty B]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)

omit [Fintype A] [Fintype B] [Nonempty B] [Fintype J] in
theorem coef_map {K : Type} [Field K] (f : Bar p →+* K) (x : A → J → Bar p) :
    f ∘ coef c x = coef (transport f c) (fun i => f ∘ x i) := by
  funext e
  rcases e with ⟨⟨i,b⟩,_|j⟩ <;> simp [coef,transport,damp]

include hb hs t in
theorem estimate_open [DecidableEq B] [Nontrivial A] [NeZero d] (ι : ℂ_[p] ≃+* ℂ) (ho : Odd p)
    (h : follows σ τ (p^d) c)
    (hp : Perfect (transport (padicResidueLift p) c) (padicResidueLift p ∘ β)) :
    ‖openSum σ τ c β d (charAt ι d)‖ ≤
      (fan (B:=B) (J:=J) o).bound * Real.sqrt ((p^d:ℕ):ℝ) ^ Fintype.card (Axis o B J) := by
  let f := padicResidueLift p
  have hm (j) : (∏ i, (f ∘ t.val i) j) = (f ∘ β) j := by
    simp only [Function.comp_apply,← map_prod,t.property.prod]
  obtain ⟨hn,hg⟩ := hp.apply o hm (fun j => (map_ne_zero f).mpr (hb j))
  rw [← coef_map] at hg
  have hz (e) : coef c t.val e ≠ 0 := by
    apply (map_ne_zero f).mp
    change (f ∘ coef c t.val) e ≠ 0
    rw [coef_map];exact hn e
  rw [← as_open o σ τ t hb hs c ι]
  exact (spin o σ τ).raw_bound _ ι (NeZero.pos d) (shift_coef o σ τ t c h) ho
    (table_unimod _) (term_inj _) hz hg (marking o (Classical.arbitrary B))
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Descent
variable [Fintype I] {d s : ℕ} (σ : Equiv.Perm I)
def value (x y : I → Bar p) := ∑ i, y i * x i

theorem value_fixed {x y : I → Bar p}
    (hx : invariant σ (p^d) x) (hy : invariant σ (p^d) y) :
    (value x y) ^ (p^d) = value x y := by
  rw [value,sum_pow_char_pow,← Equiv.sum_comp σ (fun i => y i * x i)]
  exact sum_congr rfl fun i _ => by rw [mul_pow,hx,hy]

theorem nonzero_value (hd : 1 ≤ d) (x : I → Bar p) (hn : ∃ i, x i ≠ 0) :
    ∃ y : V σ p d, value x y.val ≠ 0 := by
  let f : (I → Bar p) →ₗ[Bar p] Bar p := {
    toFun := value x
    map_add' a b := by simp [value,add_mul,sum_add_distrib]
    map_smul' c u := by simp [value,mul_assoc,mul_sum] }
  by_contra! h
  obtain ⟨i,hi⟩ := hn
  have he := separate σ hd f (fun z hz => h ⟨z,hz⟩) i
  change (∑ j, vec i j * x j) = 0 at he
  simp [vec,Pi.single_apply,ite_mul] at he
  exact hi he

theorem value_onto (hd : 1 ≤ d) {x : I → Bar p} (hx : invariant σ (p^d) x)
    (hn : ∃ i, x i ≠ 0) (a : Ext p d 1) : ∃ y : V σ p d, value x y.val = a.val := by
  obtain ⟨w,hw⟩ := nonzero_value σ hd x hn
  let b := a.val / value x w.val
  have hb : b^(p^d) = b := by
    unfold b
    rw [div_pow,(fixed_std hd).mp a.property,value_fixed σ hx w.property]
  refine ⟨⟨fun i => b*w.val i,fun i => ?_⟩,?_⟩
  · change b*w.val (σ i) = (b*w.val i)^(p^d)
    rw [move,mul_pow,hb]
  change (∑ i, b*w.val i*x i) = _
  simp only [mul_assoc,← mul_sum]
  exact div_mul_cancel₀ _ hw
end Descent

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)

variable (h : follows σ τ (p^d) c) (x : Pts σ τ d β)
variable (ι : ℂ_[p] ≃+* ℂ)

include h in
theorem pair_fixed (hd : 1 ≤ d) (y : B → V σ p d) :
    pairing σ c x.val y ∈ FqSubfield p d 1 := by
  apply (fixed_std hd).mpr
  rw [pairing,sum_pow_char_pow]
  exact sum_congr rfl fun b _ =>
    value_fixed σ (shift_line σ τ x c h b) (y b).property

theorem pair_add (y z : B → V σ p d) :
    pairing σ c x.val (y+z) = pairing σ c x.val y + pairing σ c x.val z := by
  simp [pairing,add_mul,sum_add_distrib]

theorem pair_at (b : B) (v : V σ p d) :
    pairing σ c x.val (Pi.single b v) = value (evalLine c x.val b) v.val := by
  rw [pairing,sum_eq_single b]
  · rw [Pi.single_eq_same];rfl
  · intro i _ hi;rw [Pi.single_eq_of_ne hi];simp
  simp

include h in
def asAddChar (hd : 1 ≤ d) : AddChar (B → V σ p d) ℂ where
  toFun y := charAt ι d (pairing σ c x.val y)
  map_zero_eq_one' := by
    let a : Ext p d 1 := ⟨_,pair_fixed σ τ c h x hd 0⟩
    have he : a = 0 := Subtype.ext (by simp [a,pairing])
    exact (charAt_val ι a).trans (by rw [he,AddChar.map_zero_eq_one])
  map_add_eq_mul' y z := by
    let a (y : B → V σ p d) : Ext p d 1 := ⟨_,pair_fixed σ τ c h x hd y⟩
    have he : a (y+z) = a y + a z := Subtype.ext (pair_add σ τ c x _ _)
    change charAt ι d (a (y+z)).val = charAt ι d (a y).val * charAt ι d (a z).val
    rw [charAt_val,charAt_val,charAt_val,he,AddChar.map_add_eq_mul]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
variable (h : follows σ τ (p^d) c) (x : Pts σ τ d β)
variable (ι : ℂ_[p] ≃+* ℂ)

def vanishes (c : A → B → Option J → Bar p) (t : A → J → Bar p) :=
  ∀ b i, evalLine c t b i = 0

include h in
theorem nontrivial_char (hd : 1 ≤ d) (hne : ¬ vanishes c x.val) :
    asAddChar σ τ c h x ι hd ≠ 1 := by
  obtain ⟨b,hb⟩ := not_forall.mp hne
  have hi := not_forall.mp hb
  intro he
  apply Spin.nontriv ι d 1
  apply AddChar.ext
  intro a
  obtain ⟨w,hw⟩ := value_onto σ hd (shift_line σ τ x c h b) hi a
  have ht := DFunLike.congr_fun he (Pi.single b w)
  rw [one_apply] at ht ⊢
  change charAt ι d (pairing σ c x.val (Pi.single b w)) = 1 at ht
  rw [pair_at,hw,charAt_val] at ht
  exact ht

theorem at_zero : charAt ι d 0 = 1 := by
  exact (charAt_val ι (0:Ext p d 1)).trans (AddChar.map_zero_eq_one _)

def scale (A B : Type) [Fintype A] [Fintype B] (q : ℕ) : ℕ := q^(Fintype.card A * Fintype.card B)

include h in
theorem per_point [NeZero d] :
    (∑ y : B → V σ p d, charAt ι d (pairing σ c x.val y)) =
      if vanishes c x.val then (scale A B (p^d) : ℂ) else 0 := by
  split
  · next hv =>
    simp only [pairing,hv _ _,mul_zero,sum_const_zero,at_zero,sum_const,card_univ,nsmul_eq_mul,
      mul_one,Fintype.card_fun,card_V,scale,pow_mul]
  next hn =>
    exact AddChar.sum_eq_zero_of_ne_one (nontrivial_char σ τ c h x ι (NeZero.pos d) hn)
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

variable {k L : Type} [Field k] [Field L] [Algebra k L]

namespace Part
variable {T : Type} [Zero T] [Fintype I]

def fill (s : Finset I) (y : ↥s → {x : T // x ≠ 0}) (i : I) :=
  if hi : i ∈ s then (y ⟨i,hi⟩).val else 0

omit [Fintype I] in
theorem fill_apply {s : Finset I} (y : ↥s → {x : T // x ≠ 0}) (i : ↥s) :
    fill s y i.val = (y i).val := by simp [fill,i.property]

omit [Fintype I] in
theorem zero_of {s : Finset I} (y : ↥s → {x : T // x ≠ 0}) {i : I} (hi : i ∉ s) :
    fill s y i = 0 := by simp [fill,hi]

def support (z : I → T) := univ.filter fun i => z i ≠ 0

theorem support_fill {s : Finset I} (y : ↥s → {x : T // x ≠ 0}) :
    support (fill s y) = s := by
  ext i
  by_cases h : i ∈ s
  · simp [support,fill,h,(y ⟨i,h⟩).property]
  simp [support,fill,h]

def equiv (I T : Type) [Fintype I] [Zero T] :
    (Σ s : Finset I, ↥s → {x : T // x ≠ 0}) ≃ (I → T) :=
  Equiv.ofBijective (fun y => fill y.1 y.2) (by
    constructor
    · rintro ⟨s,x⟩ ⟨t,y⟩ he
      change fill s x = fill t y at he
      have ht : s = t := (support_fill x).symm.trans ((congrArg support he).trans (support_fill y))
      subst t
      have hx : x = y := by
        funext i
        exact Subtype.ext ((fill_apply x i).symm.trans ((congrFun he _).trans (fill_apply y i)))
      rw [hx]
    intro z
    let y : ↥(support z) → {x : T // x ≠ 0} := fun i => ⟨z i.val,(mem_filter.mp i.property).2⟩
    refine ⟨⟨support z,y⟩,?_⟩
    funext i
    by_cases hi : z i ≠ 0
    · exact fill_apply y ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp [fill,support,not_ne_iff.mp hi])

theorem sum_parts [Fintype T] [DecidableEq T] {G : Type} [AddCommMonoid G] (f : (I → T) → G) :
    (∑ z, f z) = ∑ s : Finset I, ∑ y : ↥s → {x : T // x ≠ 0}, f (fill s y) := by
  rw [← Equiv.sum_comp (equiv I T) f,Fintype.sum_sigma];rfl
end Part

end

/- Partition the Fourier variables by their nonzero coordinates. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
variable (h : follows σ τ (p^d) c) (x : Pts σ τ d β)
variable (ι : ℂ_[p] ≃+* ℂ)

theorem pair_part (s : Finset B) (y : ↥s → OpenV σ p d) :
    pairing σ c x.val (Part.fill s y) =
      pairing σ (restricted c s) x.val (fun b => (y b).val) := by
  rw [pairing,pairing,← Fintype.sum_subset (s:=s) (f:=fun b =>
      ∑ i, (Part.fill s y b).val i * evalLine c x.val b i) (by
        intro b hh;by_contra hb;rw [Part.zero_of y hb] at hh;simp at hh)]
  rw [← sum_coe_sort]
  refine sum_congr rfl fun b _ => ?_
  rw [Part.fill_apply];rfl

def satisfying (d : ℕ) [NeZero d] (β : J → Bar p) (c : A → B → Option J → Bar p) :=
  univ.filter fun x : Pts σ τ d β => vanishes c x.val

variable [NeZero d]
include h in
theorem support_sum :
    (∑ s : Finset B, openSum σ τ (restricted c s) β d (charAt ι d)) =
      (satisfying σ τ d β c).card * (scale A B (p^d) : ℂ) := by
  have hv (x : Pts σ τ d β) :
      (∑ s : Finset B, ∑ y : ↥s → OpenV σ p d,
        charAt ι d (pairing σ (restricted c s) x.val (fun b => (y b).val))) =
      if vanishes c x.val then (scale A B (p^d) : ℂ) else 0 := by
    rw [← per_point σ τ c h x ι,Part.sum_parts (fun y : B → V σ p d => charAt ι d (pairing σ c x.val y))]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro y _
    exact congrArg (charAt ι d) (pair_part σ τ c x s y).symm
  unfold openSum
  rw [sum_comm]
  refine (sum_congr rfl (fun x _ => hv x)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

omit [Fintype B] in
theorem empty_sum :
    openSum σ τ (restricted c ∅) β d (charAt ι d) = Fintype.card (Pts σ τ d β) := by
  have : IsEmpty ↥(∅ : Finset B) := by infer_instance
  simp [openSum,pairing,at_zero]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
def cost (o : A) (J : Type) [Fintype J] (s : Finset B) : ℕ :=
  if _h : Nonempty ↥s then (fan (B:=↥s) (J:=J) o).bound else 0

def budget (o : A) (B J : Type) [Fintype B] [Fintype J] :=
  ∑ s ∈ (univ : Finset (Finset B)).erase ∅, cost o J s

theorem axis_estimate (s : Finset B) (hB : Fintype.card B + 1 = Fintype.card J) :
    Fintype.card (Axis o ↥s J) ≤ (Fintype.card A - Fintype.card J) +
      2 * (Fintype.card A * Fintype.card B) := by
  have hn := Fintype.card_pos_iff.mpr ⟨o⟩
  have hn' : Fintype.card A - 1 + 1 = Fintype.card A := Nat.sub_add_cancel hn
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,core_card]
  have hx := Nat.mul_le_mul_left (Fintype.card A) (card_le_univ s)
  rw [← hB]
  have he : (Fintype.card A - 1) * (Fintype.card B + 1) + (Fintype.card B + 1) =
      Fintype.card A * (Fintype.card B + 1) := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,hn']
  rw [Nat.mul_add (Fintype.card A),mul_one] at he
  omega

theorem power_scale (s : Finset B) (hB : Fintype.card B + 1 = Fintype.card J) {q : ℕ}
    (hq : 1 ≤ q) :
    Real.sqrt q ^ Fintype.card (Axis o ↥s J) ≤
      Real.sqrt q ^ (Fintype.card A - Fintype.card J) * (scale A B q:ℝ) := by
  refine (pow_le_pow_right₀ (Real.one_le_sqrt.mpr (show (1:ℝ) ≤ q by exact_mod_cast hq))
    (axis_estimate o s hB)).trans ?_
  rw [pow_add,pow_mul,Real.sq_sqrt (by positivity),scale,Nat.cast_pow]
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
variable [Nontrivial A] [NeZero d] (ι : ℂ_[p] ≃+* ℂ) (ho : Odd p)
    (hB : Fintype.card B + 1 = Fintype.card J) (h : follows σ τ (p^d) c)
    (hp : Perfect (transport (padicResidueLift p) c) (padicResidueLift p ∘ β))

include hb hs t ho hB h hp in
theorem estimate_term (s : Finset B) (hne : s ≠ ∅) :
    ‖openSum σ τ (restricted c s) β d (charAt ι d)‖ ≤
      (cost o J s:ℝ) * (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) *
        (scale A B (p^d) : ℝ)) := by
  have hne' : Nonempty ↥s := nonempty_coe_sort.mpr (nonempty_iff_ne_empty.mpr hne)
  have hc : follows σ τ (p^d) (restricted c s) := fun i b => h i b.val
  rw [cost,dite_eq_left hne']
  exact (estimate_open o σ τ t hb hs (restricted c s) ι ho hc (hp.part s)).trans
    (mul_le_mul_of_nonneg_left (power_scale o s hB (pow_pos (Fact.out : p.Prime).pos _))
      (Nat.cast_nonneg _))

include hb hs t ι ho hB h hp in
theorem budget_sum :
    ‖((satisfying σ τ d β c).card:ℂ) * (scale A B (p^d) : ℂ) -
      Fintype.card (Pts σ τ d β)‖ ≤ (budget o B J : ℝ) *
      (Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) *
        (scale A B (p^d) : ℝ)) := by
  rw [← support_sum σ τ c h ι,← add_sum_erase _ _ (mem_univ (∅:Finset B)),
    empty_sum,add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [budget,Nat.cast_sum,Finset.sum_mul]
  exact sum_le_sum fun s hd => estimate_term o σ τ t hb hs c ι ho hB h hp s (mem_erase.mp hd).1
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
variable [Nontrivial A] [NeZero d] (ι : ℂ_[p] ≃+* ℂ) (ho : Odd p)
    (hB : Fintype.card B + 1 = Fintype.card J) (h : follows σ τ (p^d) c)
    (hp : Perfect (transport (padicResidueLift p) c) (padicResidueLift p ∘ β))

omit [Fintype A] [Fintype B] [Fintype J] [Nontrivial A] in
theorem combine (x y z l : ℕ) {r : ℝ} (hl : 0 < l)
    (h : ‖(x:ℂ)*l - z‖ ≤ r * l) (g : ‖(y:ℂ)*l - z‖ ≤ r * l) :
    |(x:ℝ) - y| ≤ 2*r := by
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hl : (0:ℝ)<l)
  have he := (norm_sub_le ((x:ℂ)*l - z) ((y:ℂ)*l - z)).trans (add_le_add h g)
  rw [sub_sub_sub_cancel_right,← sub_mul,norm_mul,Complex.norm_natCast] at he
  have hn : ‖(x:ℂ)-y‖ = |(x:ℝ)-y| := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [hn] at he
  linarith only [he]

include hb hs ho hB h hp in
theorem satisfy_pair (hβ : invariant τ (p^d) β)
    {γ : J → Bar p} (hg : ∀ j, γ j ≠ 0) (hγ : invariant τ (p^d) γ)
    (c' : A → B → Option J → Bar p) (h' : follows σ τ (p^d) c')
    (hp' : Perfect (transport (padicResidueLift p) c') (padicResidueLift p ∘ γ)) :
    |((satisfying σ τ d β c).card:ℝ) - (satisfying σ τ d γ c').card| ≤
      (2*(budget o B J:ℝ)) * Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) := by
  obtain ⟨x⟩ := points_ex σ τ o (NeZero.pos d) hβ hb
  obtain ⟨y⟩ := points_ex σ τ o (NeZero.pos d) hγ hg
  obtain ⟨u⟩ := PhasePath.cp_equiv p
  have h₁ := budget_sum o σ τ x hb hs c u ho hB h hp
  have h₂ := budget_sum o σ τ y hg hs c' u ho hB h' hp'
  rw [Fintype.card_congr (fibreEquiv σ τ x y hb hg),← mul_assoc] at h₁
  rw [← mul_assoc] at h₂
  have h₀ : 0 < scale A B (p^d) := pow_pos (pow_pos (Fact.out : p.Prime).pos _) _
  rw [mul_assoc]
  exact combine _ _ _ _ h₀ h₁ h₂
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

variable {e : B → Option J → L} (he : ∀ b, Line α (e b))
    (hg : RowGood e)

def combineRows (e : B → Option J → L) (y : B → L) (j : J) := ∑ b, e b (some j) * y b

include he in
theorem combined_zero (y : B → L) : ∑ j, combineRows e y j = 0 := by
  unfold combineRows
  rw [sum_comm]
  exact sum_eq_zero fun b _ => by rw [← sum_mul,(he b).zero,zero_mul]

include he hg in
theorem line_independent (r : J) (y : B → L)
    (h : ∀ j, j ≠ r → combineRows e y j = 0) : y = 0 := by
  have hh : ∀ j, combineRows e y j = 0 := by
    intro j
    by_cases hj : j = r
    · subst j
      have hx := combined_zero he y
      rw [sum_eq_single_of_mem r (mem_univ _) (fun i _ hi => h i hi)] at hx
      exact hx
    exact h j hj
  by_contra hn
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  refine hg oneDir y ⟨some r,one_ne_zero⟩ ⟨b,hb⟩ (fun b _ => ?_) ?_
  · simp [Fintype.sum_option,oneDir,(he b).zero]
  rintro (_|j) hj
  · exact (hj rfl).elim
  exact hh j

include he hg in
theorem line_span (r : J) (hd : Fintype.card B + 1 = Fintype.card J) (v : Core r → L) :
    ∃ y, ∀ j : Core r, combineRows e y j.val = v j := by
  let f : (B → L) →ₗ[L] (Core r → L) := {
    toFun y j := combineRows e y j.val
    map_add' x y := by funext j;simp [combineRows,mul_add,sum_add_distrib]
    map_smul' a y := by funext j;simp [combineRows,mul_left_comm _ a,mul_sum] }
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro y hy
    exact line_independent he hg r y (fun j hj => congrFun hy ⟨j,hj⟩)
  have heq : finrank L (B → L) = finrank L (Core r → L) := by
    rw [finrank_pi,finrank_pi,core_card];omega
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi v
  exact ⟨y,congrFun hy⟩

end Table

end

/- Recover the affine parameter of each row. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {α : J → L} {r : J}

variable {e : B → Option J → L} (he : ∀ b, Line α (e b))
    (hg : RowGood e)

omit [Fintype B] in
include he in
theorem affine_zero {x : J → L} (b : B) :
    e b none + ∑ j, e b (some j) * x j = ∑ j, e b (some j) * (x j + α j) := by
  rw [(he b).origin,add_comm]
  simp [mul_add,sum_add_distrib,mul_comm (α _)]

include he hg in
theorem affine_unique (r : J) (hd : Fintype.card B + 1 = Fintype.card J) {x : J → L}
    (h : ∀ b, e b none + ∑ j, e b (some j) * x j = 0) :
    ∀ j, x j + α j = x r + α r := by
  let w (j) := (x j + α j) - (x r + α r)
  have hw (b : B) : (∑ j, e b (some j) * w j) = 0 := by
    simp only [w,mul_sub,sum_sub_distrib,← sum_mul,← affine_zero he,h,(he b).zero,zero_mul,sub_zero]
  intro j
  by_cases hj : j = r
  · rw [hj]
  obtain ⟨y,hy⟩ := line_span he hg r hd (fun i => if i.val = j then 1 else 0)
  have hz : (∑ i, combineRows e y i * w i) = 0 := by
    unfold combineRows
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_eq_zero fun b _ => by
      simp only [mul_right_comm (e b _) (y b),← sum_mul,hw,zero_mul]
  apply sub_eq_zero.mp
  rw [sum_eq_single_of_mem j (mem_univ _)] at hz
  · rw [hy ⟨j,hj⟩,ite_eq_left rfl,one_mul] at hz
    exact hz
  intro i _ hij
  by_cases hi : i = r
  · simp [w,hi]
  rw [hy ⟨i,hi⟩,ite_eq_right hij,zero_mul]

omit [Fintype B] in
include he in
theorem affine_on (y : L) (b : B) :
    e b none + ∑ j, e b (some j) * (y - α j) = 0 := by
  rw [affine_zero he]
  simp only [sub_add_cancel,← sum_mul,(he b).zero,zero_mul]

end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
variable [NeZero d] {a : J → Bar p}
    (ha : invariant τ (p^d) a) (hc : ∀ i b, Line a (c i b))
    (hg : ∀ i, RowGood (c i)) (hB : Fintype.card B + 1 = Fintype.card J)

def words (d : ℕ) [NeZero d] (a b : J → Bar p) : Finset (V σ p d) :=
  univ.filter fun u => ∀ j, (∏ i, (u.val i - a j)) = b j

omit [Fintype B] in
def matrixOf (u : V σ p d) (hu : u ∈ words σ d a β) (ha : invariant τ (p^d) a) :
    Pts σ τ d β where
  val i j := u.val i - a j
  property := ⟨fun i j => by rw [move,ha,sub_pow_char_pow],(mem_filter.mp hu).2⟩

include ha hc hg hB in
theorem satisfy_eq (r : J) :
    (words σ d a β).card = (satisfying σ τ d β c).card := by
  apply card_bij (fun u hu => matrixOf σ τ u hu ha)
  · intro u hu
    refine mem_filter.mpr ⟨mem_univ _,fun b i => ?_⟩
    exact affine_on (hc i) (u.val i) b
  · intro u hu v hv h
    apply Subtype.ext
    funext i
    exact sub_left_injective (show u.val i - a r = v.val i - a r from
      congrFun (congrFun (congrArg Subtype.val h) i) r)
  intro x hx
  have hz := (mem_filter.mp hx).2
  have he (i j) : x.val i j + a j = x.val i r + a r :=
    affine_unique (he:=hc i) (hg i) r hB (x:=x.val i) (fun b => hz b i) j
  let u : V σ p d := ⟨fun i => x.val i r + a r, fun i => by
    change x.val (σ i) r + a r = (x.val i r + a r)^(p^d)
    rw [← he (σ i) (τ r),x.property.move,ha,add_pow_char_pow]⟩
  have ht (i j) : u.val i - a j = x.val i j := sub_eq_of_eq_add (he i j).symm
  have hu : u ∈ words σ d a β := mem_filter.mpr ⟨mem_univ _,fun j => by
    simp only [ht,x.property.prod]⟩
  exact ⟨u,hu,Subtype.ext (funext fun i => funext (ht i))⟩
end Table

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Table
open Descent Fibre

variable {A B : Type} [Fintype A] [Fintype B] [Fintype J]
variable (o : A) (σ : Equiv.Perm A) (τ : Equiv.Perm J) {d : ℕ} {β : J → Bar p}
variable (t : Pts σ τ d β) (hb : ∀ j, β j ≠ 0) (hs : reaches σ)
variable (c : A → B → Option J → Bar p)
variable [NeZero d] [Nontrivial A] {a γ : J → Bar p}

include hb hs in
theorem estimate_words (B : Type) [Fintype B] (ho : Odd p)
    (r : J) (hB : Fintype.card B + 1 = Fintype.card J)
    (ha : invariant τ (p^d) a)
    (hβ : invariant τ (p^d) β) (hg : ∀ j, γ j ≠ 0) (hγ : invariant τ (p^d) γ)
    (ha₁ : Eligible B (padicResidueLift p) σ τ (p^d) a β)
    (ha₂ : Eligible B (padicResidueLift p) σ τ (p^d) a γ) :
    |((words σ d a β).card:ℝ) - (words σ d a γ).card| ≤
      (2*(budget o B J:ℝ)) * Real.sqrt ((p^d:ℕ):ℝ) ^ (Fintype.card A - Fintype.card J) := by
  obtain ⟨c₁,h₁,hc₁,hp₁⟩ := ha₁
  obtain ⟨c₂,h₂,hc₂,hp₂⟩ := ha₂
  rw [satisfy_eq σ τ c₁ ha h₁ (Perfect.back _ hp₁).good hB r,
    satisfy_eq σ τ c₂ ha h₂ (Perfect.back _ hp₂).good hB r]
  exact satisfy_pair o σ τ hb hs c₁ ho hB hc₁ hp₁ hβ hg hγ c₂ hc₂ hp₂
end Table

end

end Toric

end TgfqtShortProof
