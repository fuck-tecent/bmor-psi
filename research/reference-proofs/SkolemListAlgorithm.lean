import SkolemEffectivePeriod
import Conjectures.Goldbach.Anon13Eventual.ApPrimInt
import Conjectures.Goldbach.Anon13Eventual.ApPrimNat

/-!
# From an effective period to a computable zero-set list
Compile SkolemEffectivePeriod first, with research/reference-proofs on LEAN_PATH.
The period is enlarged to a factorial multiple. No polynomial runtime is asserted.
-/
namespace SkolemLists
open Primrec AP.Q SkolemPeriod
abbrev Input := List ℤ × List ℤ
abbrev State := List ℤ × ℕ × List ℤ

def dot (x : State) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, x.1.getD i 0 * x.2.2.getD (x.2.1+i) 0

theorem pr_dot : Primrec₂ dot := by
  have h : Primrec₂ (fun (x : State) (p : ℕ × ℤ) =>
      p.2 + x.1.getD p.1 0 * x.2.2.getD (x.2.1+p.1) 0) :=
    (pr_zadd.comp (snd.comp snd) (pr_zmul.comp
      ((list_getD 0).comp (fst.comp fst) (fst.comp snd))
      ((list_getD 0).comp (snd.comp (snd.comp fst))
        (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp snd))))).to₂
  refine (nat_rec (const (0 : ℤ)) h).of_eq fun x k => ?_
  induction k with
  | zero => simp [dot]
  | succ k ih => simp only [ih, dot, Finset.sum_range_succ]

def run (x : Input) (n : ℕ) : List ℤ :=
  n.rec (motive := fun _ => List ℤ) x.2 fun j l => l ++ [dot (x.1,j,l) x.1.length]

theorem pr_run : Primrec₂ run :=
  nat_rec snd (g := fun (x : Input) (p : ℕ × List ℤ) => p.2 ++ [dot (x.1,p) x.1.length])
    (list_concat.comp (snd.comp snd) (pr_dot.comp (pair (fst.comp fst) snd)
      (list_length.comp (fst.comp fst)))).to₂

def term (x : Input) (n : ℕ) : ℤ := (run x n).getD n 0

theorem pr_term : Primrec₂ term :=
  ((list_getD 0).comp (pr_run.comp fst snd) snd).to₂

theorem term_eq (c v : List ℤ) (u : ℕ → ℤ) (hk : 0 < c.length)
    (hv : v.length = c.length) (hi : ∀ i < c.length, u i = v.getD i 0)
    (hu : ∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, c.getD i 0 * u (n+i)) :
    term (c,v) = u := by
  have spec (n : ℕ) : (run (c,v) n).length = n+c.length ∧
      ∀ i < n+c.length, (run (c,v) n).getD i 0 = u i := by
    induction n with
    | zero => exact ⟨by simp [run,hv], fun i h => (hi i (by omega)).symm⟩
    | succ n ih =>
      let l := run (c,v) n
      have hl : l.length = n+c.length := ih.1
      rw [show run (c,v) (n+1) = l ++ [dot (c,n,l) c.length] from rfl]
      refine ⟨by simp [hl]; omega, ?_⟩
      intro i h
      by_cases h' : i < n+c.length
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact ih.2 i h'
      have he : i = n+c.length := by omega
      rw [he, List.getD_append_right _ _ _ _ hl.le, hl, Nat.sub_self, hu]
      change dot (c,n,l) c.length = _
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg (c.getD j 0 * ·) (ih.2 _ (Nat.add_lt_add_left (Finset.mem_range.mp hj) n))
  funext n
  exact (spec n).2 n (by omega)

def weight (xs : List ℤ) : ℕ := xs.foldr (fun z n => Encodable.encode z + n) 0

theorem pr_weight : Primrec weight :=
  list_foldr .id (const 0) (h := fun (_ : List ℤ) (p : ℤ × ℕ) => Encodable.encode p.1 + p.2)
    (nat_add.comp (Primrec.encode.comp (fst.comp snd)) (snd.comp snd)).to₂

theorem weight_bound (xs : List ℤ) (z : ℤ) (hz : z ∈ xs) : z.natAbs ≤ weight xs := by
  have h : z.natAbs ≤ Encodable.encode z := by
    cases z with
    | ofNat n => change n ≤ 2*n; omega
    | negSucc n => change n+1 ≤ 2*n+1; omega
  induction xs with
  | nil => simp at hz
  | cons a l ih =>
    change z.natAbs ≤ Encodable.encode a + weight l
    rcases List.mem_cons.mp hz with rfl | h'
    · omega
    · exact (ih h').trans (Nat.le_add_left _ _)

abbrev Params := Input × ℕ × ℕ
def package (p : Params) := SkolemPeriod.encode (term p.1) p.2.1 p.2.2

theorem pr_select {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ → ℤ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).filter (fun i => g a i == 0)) := by
  have step : Primrec₂ (fun (a : α) (p : ℕ × List ℕ) =>
      if g a p.1 = 0 then p.1 :: p.2 else p.2) :=
    (Primrec.ite (Primrec.eq.comp (hg.comp fst (fst.comp snd)) (const 0))
      (list_cons.comp (fst.comp snd) (snd.comp snd)) (snd.comp snd)).to₂
  refine (list_foldr hf (const []) step).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons i l ih => simp [List.filter_cons,ih]

theorem pr_package : Primrec package := by
  have h₁ : Primrec (fun p : Params => (List.range (p.2.1+1)).filter
      (fun i => term p.1 i == 0)) :=
    pr_select (list_range.comp (succ.comp (fst.comp snd)))
      (g := fun (p : Params) i => term p.1 i) (pr_term.comp (fst.comp fst) snd).to₂
  have h₂ : Primrec (fun p : Params => (List.range p.2.2).filter
      (fun i => term p.1 (p.2.1+1+i) == 0)) :=
    pr_select (list_range.comp (snd.comp snd))
      (g := fun (p : Params) i => term p.1 (p.2.1+1+i))
      (pr_term.comp (fst.comp fst) (nat_add.comp (succ.comp (fst.comp (snd.comp fst))) snd)).to₂
  exact pair h₁ (list_map h₂ (g := fun (p : Params) i => (p.2.1+1+i,p.2.2))
    (pair (nat_add.comp (succ.comp (fst.comp (snd.comp fst))) snd)
      (snd.comp (snd.comp fst))).to₂)

def size (x : Input) := 2 + weight x.1 + weight x.2
def multiple (k : ℕ) := (2 * k.factorial^2).factorial
def alg (C : ℕ → ℕ) (x : Input) :=
  package (x,(size x+1)^(C x.1.length),multiple x.1.length)

theorem comp_alg {C : ℕ → ℕ} (hc : Computable C) : Computable (alg C) := by
  have hs : Primrec size :=
    nat_add.comp (nat_add.comp (const 2) (pr_weight.comp fst)) (pr_weight.comp snd)
  have hm : Primrec multiple :=
    pr_fact.comp (nat_mul.comp (const 2) (pr_pow.comp pr_fact (const 2)))
  have hk : Primrec (fun x : Input => x.1.length) := list_length.comp fst
  exact pr_package.to_comp.comp (Computable.id.pair
    ((pr_pow.to_comp.comp (succ.comp hs).to_comp (hc.comp hk.to_comp)).pair
      (hm.comp hk).to_comp))

theorem period_multiple (u : ℕ → ℤ) (T L P : ℕ) (hd : L ∣ P)
    (h : ∀ j, T < j → (u j = 0 ↔ u (j+L) = 0)) :
    ∀ j, T < j → (u j = 0 ↔ u (j+P) = 0) := by
  obtain ⟨m,rfl⟩ := hd
  intro j hj
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (h _ (by omega))

def Zeros : Prop := (
by
  classical
  exact
    let R := fun (c v : List ℤ) (u : ℕ → ℤ) =>
    (∀ i < c.length, u i = List.getD v i 0) ∧
    (∀ n, u (n+c.length) = ∑ i ∈ Finset.range c.length, (List.getD c i 0) * u (n+i))
    ∃ alg : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable alg ∧
    ∀ (c v : List ℤ) (u : ℕ → ℤ), 0 < c.length → v.length = c.length → R c v u →
    let out := alg (c,v)
    (∀ p ∈ out.2, 0 < p.2) ∧ ∀ n, (u n = 0 ↔ n ∈ out.1 ∨ ∃ p ∈ out.2, ∃ j : ℕ, n = p.1 + p.2*j)
)

theorem of_period (hp : Period) : Zeros := by
  obtain ⟨C,hc,h⟩ := hp
  refine ⟨alg C, comp_alg hc, ?_⟩
  intro c v u hk hv hu
  let M := size (c,v)
  have hm : 2 ≤ M := by unfold M size; omega
  have bd (l : List ℤ) (i : ℕ) (hi : i < l.length) : (l.getD i 0).natAbs ≤ weight l := by
    rw [List.getD_eq_getElem _ _ hi]
    exact weight_bound l _ (List.getElem_mem hi)
  have hr (n : ℕ) : u (n+c.length) =
      ∑ i : Fin c.length, c.getD i.val 0 * u (n+i.val) := by
    rw [hu.2, ← Fin.sum_univ_eq_sum_range]
  have hp' := h c.length hk (fun i => c.getD i.val 0) u hr M hm
    (fun i => (bd c i i.isLt).trans (by unfold M size; dsimp; omega))
    (fun i hi => by rw [hu.1 i hi]; exact (bd v i (by omega)).trans (by unfold M size; dsimp; omega))
  let L := (Finset.Icc 1 (2 * c.length.factorial^2)).lcm id
  have hd : L ∣ multiple c.length := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  dsimp only [alg, package]
  rw [term_eq c v u hk hv hu.1 hu.2]
  exact encode_spec u _ _ (Nat.factorial_pos _) (period_multiple u _ _ _ hd hp')

theorem of_active (ha : Active) : Zeros := of_period (SkolemPeriod.from_active ha)

#print axioms comp_alg
#print axioms of_period
#print axioms of_active
end SkolemLists
