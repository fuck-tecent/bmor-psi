import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleDyadic
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleControlMaximum

namespace RectangleControlSelect
open Finset
open RectangleControlMaximum (support full control)
open RectangleControlCrop (witnesses)

def atX (J S : Finset ℤ) (x : ℤ) : Finset ℤ := J.filter (fun b => x+b∈S)

theorem read_marks (A B S : Finset ℤ) :
    (∑ s∈S,(witnesses A B s).card) = ∑ x∈A,(atX B S x).card := by
  classical
  have hs (b : ℤ) :
      (S.filter (fun s => s-b∈A)).card = (A.filter (fun x => x+b∈S)).card := by
    apply Finset.card_bij (fun s _ => s-b)
    · intro s hs
      obtain ⟨hs,ha⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨ha, by simpa using hs⟩
    · intro s _ t _ e
      omega
    · intro x hx
      obtain ⟨ha,hs⟩ := Finset.mem_filter.mp hx
      exact ⟨x+b,Finset.mem_filter.mpr ⟨hs, by simpa using ha⟩,by simp⟩
  calc
    _ = ∑ b∈B,(S.filter (fun s => s-b∈A)).card := by
      simp only [witnesses,Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ b∈B,(A.filter (fun x => x+b∈S)).card := Finset.sum_congr rfl (fun b _ => hs b)
    _ = _ := by
      simp only [atX,Finset.card_filter]
      exact Finset.sum_comm

theorem mark_square (A B S : Finset ℤ) :
    (∑ x∈A,(atX B S x).card^2) ≤ S.card*B.card^2 := by
  classical
  let F (x : ℤ) := atX B S x ×ˢ atX B S x
  have hh : (A.sigma F).card≤(S ×ˢ (B ×ˢ B)).card := by
    apply Finset.card_le_card_of_injOn
      (fun w : Sigma (fun _ : ℤ => ℤ×ℤ) => (w.1+w.2.1,w.2))
    · intro w hw
      obtain ⟨_,hw⟩ := Finset.mem_sigma.mp hw
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hw
      obtain ⟨h1a,h1b⟩ := Finset.mem_filter.mp h1
      obtain ⟨h2a,_⟩ := Finset.mem_filter.mp h2
      exact Finset.mem_product.mpr ⟨h1b,Finset.mem_product.mpr ⟨h1a,h2a⟩⟩
    · intro w _ v _ he
      have e : w.2=v.2 := congrArg (fun z : ℤ×(ℤ×ℤ) => z.2) he
      have e' : w.1+w.2.1=v.1+v.2.1 := congrArg (fun z : ℤ×(ℤ×ℤ) => z.1) he
      have ek : w.1=v.1 := by rw [e] at e'; omega
      exact Sigma.ext ek (heq_of_eq e)
  simpa [F,Finset.card_sigma,Finset.card_product,pow_two] using hh

theorem mark_le (J S : Finset ℤ) (x : ℤ) :
    (atX J S x).card ≤ min J.card S.card := by
  apply le_min
  · exact Finset.card_le_card (Finset.filter_subset _ _)
  · apply Finset.card_le_card_of_injOn (fun j : ℤ => x+j)
    · intro b hb
      exact (Finset.mem_filter.mp hb).2
    · intro b _ c _ e
      change x+b=x+c at e
      omega

structure Selection (K : ℕ) (A X J S : Finset ℤ) (k t : ℕ) : Prop where
  inside : X⊆A
  nonempty : X.Nonempty
  test : J∈RectangleControlMaximum.tests K
  test_nonempty : J.Nonempty
  sums_nonempty : S.Nonempty
  k_pos : 0<k
  t_pos : 0<t
  k_le : k≤J.card
  t_le : t≤S.card
  enough_marks : ∀ x∈X,t≤(atX J S x).card
  score_budget : control K A*(J.card:ℝ)^2 ≤
    8*((Nat.log 2 (A.card+K)+1:ℕ):ℝ)*(k:ℝ)^3*(S.card:ℝ)
  mark_budget : k*S.card ≤ 2*(Nat.log 2 (A.card+K)+1)*X.card*t
  second_budget : X.card*t^2 ≤ S.card*J.card^2
  test_budget : control K A*(J.card:ℝ)≤(A.card:ℝ)^3

theorem choose {K : ℕ} (hK : 0<K) (A : Finset ℤ) (hA : A.Nonempty) :
    ∃ X J S : Finset ℤ, ∃ k t : ℕ, Selection K A X J S k t := by
  classical
  let L := Nat.log 2 (A.card+K)+1
  obtain ⟨J,hJ,hs⟩ := RectangleControlMaximum.witness_test K A
  have hA0 : 0<(A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  have hc : 0<control K A := hA0.trans_le (RectangleControlMaximum.control_bounds hK A).1
  have hJn : J.Nonempty := by
    by_contra hn
    have he : J=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hz : control K A=0 := by simpa [he,RectangleControlMaximum.score] using hs.symm
    exact hc.ne' hz
  have hb : 0<(J.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hJn
  have hscore : (full A J:ℝ)=control K A*(J.card:ℝ)^2 :=
    (div_eq_iff (by positivity : (J.card:ℝ)^2≠0)).mp hs
  have hF : 0<full A J := by
    have hr : 0<(full A J:ℝ) := by rw [hscore]; positivity
    exact_mod_cast hr
  have hJc : J.card≤K := by
    have hj := Finset.card_le_card (Finset.mem_powerset.mp hJ)
    simpa [Int.card_Ico] using hj
  let r := fun s : ℤ => (witnesses A J s).card
  obtain ⟨i,_,har,hcap⟩ := RectangleDyadic.capture (support A J) r (fun s=>r s^3)
    (A.card+K)
    (fun s _ => ((RectangleControlMaximum.witness_bound A J s).trans (min_le_left _ _)).trans (Nat.le_add_right _ _))
    (by intro s _ he; simp [he]) hF
  let k := 2^i
  let S := RectangleDyadic.layer (support A J) r i
  have hk : 0<k := by dsimp [k]; positivity
  have hS : S.Nonempty := har
  have hSR : ∀ s∈S,k≤r s ∧ r s<2*k := by
    intro s hs'
    exact (RectangleDyadic.layer_bounds hs').2
  have hkJ : k≤J.card := by
    obtain ⟨s,hs'⟩ := hS
    exact (hSR s hs').1.trans ((RectangleControlMaximum.witness_bound A J s).trans (min_le_right _ _))
  have hfirst : full A J ≤ 8*L*k^3*S.card := by
    have hpart : (∑ s∈S,r s^3) ≤ (2*k)^3*S.card := by
      calc
        _ ≤ ∑ _s∈S,(2*k)^3 := Finset.sum_le_sum (fun s hs' => Nat.pow_le_pow_left (hSR s hs').2.le 3)
        _ = _ := by simp [Nat.mul_comm]
    calc
      _ ≤ L*(∑ s∈S,r s^3) := hcap
      _ ≤ L*((2*k)^3*S.card) := Nat.mul_le_mul_left _ hpart
      _ = _ := by ring
  have hsum : k*S.card ≤ ∑ x∈A,(atX J S x).card := by
    rw [←read_marks]
    calc
      _ = ∑ _s∈S,k := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun s hs' => (hSR s hs').1)
  have hmPos : 0 < ∑ x∈A,(atX J S x).card :=
    (Nat.mul_pos hk (Finset.card_pos.mpr hS)).trans_le hsum
  let d := fun x : ℤ => (atX J S x).card
  obtain ⟨i',_,hnx,hmcap⟩ := RectangleDyadic.capture A d d (A.card+K)
    (fun x _ => ((mark_le J S x).trans (min_le_left _ _)).trans
      (hJc.trans (Nat.le_add_left _ _))) (by simp) hmPos
  let t := 2^i'
  let X := RectangleDyadic.layer A d i'
  have ht : 0 < t := by dsimp [t]; positivity
  have hXX : ∀ x∈X,x∈A ∧ t≤d x ∧ d x<2*t := by
    intro x hx
    exact RectangleDyadic.layer_bounds hx
  have htS : t≤S.card := by
    obtain ⟨x,hx⟩ := hnx
    exact (hXX x hx).2.1.trans ((mark_le J S x).trans (min_le_right _ _))
  have hm : k*S.card≤2*L*X.card*t := by
    calc
      _ ≤ L*(∑ x∈X,d x) := hsum.trans hmcap
      _ ≤ L*(∑ _x∈X,2*t) := Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun x hx => (hXX x hx).2.2.le))
      _ = _ := by simp; ring
  have hXS : X⊆A := fun _ hx => (hXX _ hx).1
  have hm2 : X.card*t^2 ≤ S.card*J.card^2 := by
    calc
      _ = ∑ _x∈X,t^2 := by simp
      _ ≤ ∑ x∈X,d x^2 := Finset.sum_le_sum (fun x hx => Nat.pow_le_pow_left (hXX x hx).2.1 2)
      _ ≤ ∑ x∈A,d x^2 := Finset.sum_le_sum_of_subset_of_nonneg hXS (by simp)
      _ ≤ _ := mark_square A J S
  have htest : control K A*(J.card:ℝ) ≤ (A.card:ℝ)^3 := by
    have hbnd : (full A J:ℝ) ≤ (A.card:ℝ)*(J.card:ℝ)*(A.card:ℝ)^2 := by
      have h0 := (RectangleControlMaximum.full_bound A J).trans
        (Nat.mul_le_mul_left (A.card*J.card) (Nat.pow_le_pow_left (min_le_left _ _) 2))
      exact_mod_cast h0
    rw [hscore] at hbnd
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = control K A*(J.card:ℝ)^2 := by ring
      _ ≤ (A.card:ℝ)*(J.card:ℝ)*(A.card:ℝ)^2 := hbnd
      _ = _ := by ring
  refine ⟨X,J,S,k,t,⟨hXS,hnx,hJ,hJn,hS,hk,ht,hkJ,htS,
    fun x hx => (hXX x hx).2.1,?_,hm,hm2,htest⟩⟩
  rw [←hscore]
  exact_mod_cast hfirst

end RectangleControlSelect
