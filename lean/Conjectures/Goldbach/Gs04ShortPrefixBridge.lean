import Mathlib
import Conjectures.Goldbach.Gs04FailureSizeBound
import Conjectures.Goldbach.Gs04RectangleDigits

open Finset

namespace ShortPrefix

private def wt (S : Finset ℕ) := ∏ p ∈ S, (p + 1)
private def val (S : Finset ℕ) := ∏ p ∈ S, p
private def ds (S : Finset ℕ) := S.powerset.image val

private theorem digits {p w t : ℕ} (hp : 0 < p) (hg : p ≤ 1 + w)
    (ht : t ≤ (p+1)*w) : ∃ a ≤ w, ∃ b ≤ w, a + p*b = t := by
  rw [Nat.add_mul, Nat.one_mul, Nat.add_comm] at ht
  obtain ⟨x,y,hx,hy,e⟩ := Conjectures.Goldbach.Gs04RectangleDigits w p w t hp (by omega) ht
  exact ⟨x,hx,y,hy,e.symm⟩

private theorem cover (S : Finset ℕ) (hp : ∀ p ∈ S, 0 < p)
    (hg : ∀ p ∈ S, p ≤ 1 + wt (S.filter (fun q => q < p)))
    (t : ℕ) (ht : t ≤ wt S) :
    ∃ A ⊆ S.powerset, (∑ U ∈ A, val U) = t := by
  induction S using Finset.induction_on_max generalizing t with
  | empty =>
    simp [wt] at ht
    by_cases h : t = 0
    · exact ⟨∅, empty_subset _, by simp [h]⟩
    · have he : t = 1 := by omega
      exact ⟨{∅}, by simp, by simp [val, he]⟩
  | insert p S hmax ih =>
    have hn : p ∉ S := fun h => (lt_irrefl p) (hmax p h)
    have gp := hg p (mem_insert_self _ _)
    rw [filter_insert, ite_eq_right (lt_irrefl p), filter_true_of_mem hmax] at gp
    have gs : ∀ q ∈ S, q ≤ 1 + wt (S.filter (fun x => x < q)) := by
      intro q hq
      have h := hg q (mem_insert_of_mem hq)
      rwa [filter_insert, ite_eq_right (not_lt_of_ge (hmax q hq).le)] at h
    have recS := ih (fun q hq => hp q (mem_insert_of_mem hq)) gs
    rw [show wt (insert p S) = (p+1)*wt S from prod_insert hn] at ht
    obtain ⟨a, ha, b, hb, hab⟩ := digits (hp p (mem_insert_self _ _)) gp ht
    obtain ⟨A,hA,eA⟩ := recS a ha
    obtain ⟨B,hB,eB⟩ := recS b hb
    have hd : Disjoint A (B.image (insert p)) := by
      rw [disjoint_left]
      intro U hU h
      obtain ⟨V, _, rfl⟩ := mem_image.mp h
      exact hn (mem_powerset.mp (hA hU) (mem_insert_self _ _))
    have hi : Set.InjOn (insert p) (↑B : Set (Finset ℕ)) :=
      insert_erase_invOn.2.injOn.mono fun U hU => notMem_mono (mem_powerset.mp (hB hU)) hn
    refine ⟨A ∪ B.image (insert p), ?_, ?_⟩
    · rw [powerset_insert]
      exact union_subset_union hA (image_subset_image hB)
    · rw [sum_union hd, sum_image hi, eA, ← hab, ← eB, mul_sum]
      congr 1
      exact sum_congr rfl fun U hU => prod_insert (notMem_mono (mem_powerset.mp (hB hU)) hn)

private theorem complete (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (hg : ∀ p ∈ S, p ≤ 1 + wt (S.filter (fun q => q < p)))
    (t : ℕ) (ht : t ≤ ∑ d ∈ ds S, d) :
    ∃ A ⊆ ds S, (∑ d ∈ A, d) = t := by
  have inv : ∀ U ∈ S.powerset, (val U).primeFactors = U :=
    fun U hU => Nat.primeFactors_prod fun p h => hp p (mem_powerset.mp hU h)
  have hi : Set.InjOn val (↑S.powerset : Set (Finset ℕ)) := by
    intro U hU V hV e
    exact (inv U hU).symm.trans ((congrArg Nat.primeFactors e).trans (inv V hV))
  have hw : t ≤ wt S := by
    unfold ds at ht
    rw [sum_image hi] at ht
    unfold wt
    rw [prod_add_one (f := fun p : ℕ => p)]
    exact ht
  obtain ⟨A,hA,eA⟩ := cover S (fun p h => (hp p h).pos) hg t hw
  refine ⟨A.image val, image_subset_image hA, ?_⟩
  rw [sum_image (hi.mono (show (↑A : Set (Finset ℕ)) ⊆ ↑S.powerset from hA))]
  exact eA

private theorem mem_ds {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (d : ℕ) :
    d ∈ ds S ↔ Squarefree d ∧ d.primeFactors ⊆ S := by
  constructor
  · intro h
    obtain ⟨U, hU, rfl⟩ := mem_image.mp h
    have hu := mem_powerset.mp hU
    have he : (val U).primeFactors = U := Nat.primeFactors_prod fun p h => hp p (hu h)
    have hs := Nat.squarefree_prod_primeFactors (val U)
    rw [he] at hs
    exact ⟨hs, by rw [he]; exact hu⟩
  · rintro ⟨h, hsub⟩
    exact mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr hsub, Nat.prod_primeFactors_of_squarefree h⟩

private theorem monoWt {A B : Finset ℕ} (h : A ⊆ B) : wt A ≤ wt B :=
  prod_le_prod_of_subset_of_one_le₀ h (fun _ _ => Nat.zero_le _) (fun _ _ _ => Nat.succ_pos _)

private theorem worst (A : Finset ℕ) (u : ℕ) (hu : u = 1 ∨ (u ∈ A ∧ 5 ≤ u))
    (h1 : 1 ∉ A) :
    wt (A.erase ((A.filter (fun s => 5 ≤ s)).sup (fun s => s))) ≤ wt (A.erase u) := by
  rcases hu with rfl | ⟨hm,hu⟩
  · rw [erase_eq_of_notMem h1]
    exact monoWt (erase_subset _ _)
  have h : u ∈ A.filter (fun s => 5 ≤ s) := mem_filter.mpr ⟨hm,hu⟩
  obtain ⟨w,hw,e⟩ := exists_mem_eq_sup _ ⟨u,h⟩ (fun s => s)
  have huw : u ≤ w := e ▸ (le_sup (f := fun s => s) h)
  rw [e]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos u)
  calc
    _ ≤ (w+1) * wt (A.erase w) := Nat.mul_le_mul_right _ (Nat.succ_le_succ huw)
    _ = wt A := mul_prod_erase A (fun s => s+1) (mem_filter.mp hw).1
    _ = _ := (mul_prod_erase A (fun s => s+1) hm).symm

private theorem shortBound (A : Finset ℕ) (h2 : 2 ∈ A) (h3 : 3 ∈ A)
    (hc : 2 ≤ (A.filter (fun s => 5 ≤ s ∧ s ≤ 13)).card)
    (r u : ℕ) (hr : r ≤ 73) (hu : u = 1 ∨ 5 ≤ u) :
    r ≤ 1 + wt ((A.filter (fun s => s < r)).erase u) := by
  let B := (A.filter (fun s => s < r)).erase u
  have hm (x : ℕ) (hx : x ∈ A) (hl : x < r) (hn : x ≠ u) : x ∈ B :=
    mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hx,hl⟩⟩
  by_cases h : r ≤ 2
  · have hh : 1 ≤ wt B := prod_pos (fun i _ => Nat.succ_pos i)
    change r ≤ 1 + wt B
    omega
  have hb := hm 2 h2 (by omega) (by omega)
  by_cases k : r ≤ 3
  · exact le_trans (show r ≤ 1 + wt {2} by simp [wt]; omega)
      (Nat.add_le_add_left (monoWt (singleton_subset_iff.mpr hb)) _)
  have hd := hm 3 h3 (by omega) (by omega)
  have hs : ({2,3} : Finset ℕ) ⊆ B := insert_subset hb (singleton_subset_iff.mpr hd)
  by_cases j : r ≤ 13
  · exact le_trans (show r ≤ 1 + wt {2,3} by simpa [wt] using j)
      (Nat.add_le_add_left (monoWt hs) _)
  obtain ⟨a,ha,b,hb',hne⟩ := one_lt_card.mp hc
  obtain ⟨x,hx,hxu⟩ : ∃ x ∈ A.filter (fun s => 5 ≤ s ∧ s ≤ 13), x ≠ u := by
    by_cases e : a = u
    · exact ⟨b,hb',by omega⟩
    exact ⟨a,ha,e⟩
  obtain ⟨ha',hl,hh⟩ := mem_filter.mp hx
  have hxB := hm x ha' (by omega) hxu
  refine le_trans ?_ (Nat.add_le_add_left (monoWt (insert_subset hxB hs)) 1)
  have hn : x ∉ ({2,3} : Finset ℕ) := by simp; omega
  rw [wt,prod_insert hn]
  simp
  omega

end ShortPrefix

open ShortPrefix

theorem Conjectures.Goldbach.Gs04ShortPrefixBridge : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    let R := fun m : ℕ => C (D m) ∧ ∀ r ∈ P m, 5 ≤ r → C ((D m).filter (fun d => ¬ r ∣ d))
    let G := fun m r : ℕ => ∀ u : ℕ, (u = 1 ∨ (u ∈ T m r ∧ 5 ≤ u)) →
      r ≤ 1 + ∏ s ∈ (T m r).erase u, (s+1)
    let W := fun m r : ℕ => ((T m r).filter (fun s => 5 ≤ s)).sup (fun s => s)
    let L := fun m r : ℕ => r ≤ 1+∏ s ∈ (T m r).erase (W m r),(s+1)
    ∀ m : ℕ, 0 < m → 6 ∣ m → 2≤((P m).filter (fun s => 5 ≤ s ∧ s≤13)).card →
      (∀ r ∈ P m, 73<r → (∏ s ∈ T m r,s)<r^2 → L m r) → R m) := by
  classical
  intro D P T C R G W L m hm h6 hc hL
  have ep : P m = m.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hm.ne']
    exact ⟨fun h => (mem_filter.mp h).2, fun h =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1.pos,Nat.le_of_dvd hm h.2⟩,h⟩⟩
  have hp : ∀ p ∈ P m, Nat.Prime p := fun _ h => (mem_filter.mp h).2.1
  have h1 : 1 ∉ P m := fun h => Nat.not_prime_one (hp 1 h)
  have h2 : 2 ∈ P m := by
    rw [ep,Nat.mem_primeFactors_of_ne_zero hm.ne']
    exact ⟨Nat.prime_two,dvd_trans (by decide : 2 ∣ 6) h6⟩
  have h3 : 3 ∈ P m := by
    rw [ep,Nat.mem_primeFactors_of_ne_zero hm.ne']
    exact ⟨Nat.prime_three,dvd_trans (by decide : 3 ∣ 6) h6⟩
  have hg (r : ℕ) (hr : r ∈ P m) : G m r := by
    by_contra hn
    have hs := Conjectures.Goldbach.Gs04FailureSizeBound m hm r hr hn
    apply hn
    intro u hu
    by_cases h : r ≤ 73
    · exact shortBound (P m) h2 h3 hc r u h (hu.imp_right And.right)
    exact le_trans (hL r hr (lt_of_not_ge h) hs)
      (Nat.add_le_add_left (worst (T m r) u hu (fun h => h1 (mem_filter.mp h).1)) 1)
  have good (u : ℕ) (hu : u = 1 ∨ 5 ≤ u) : C (ds ((P m).erase u)) := by
    apply ShortPrefix.complete _ (fun p h => hp p (mem_erase.mp h).2)
    intro r hr
    rw [filter_erase]
    have h := hg r (mem_erase.mp hr).2
    by_cases e : u ∈ T m r
    · exact h u (hu.imp_right fun k => ⟨e,k⟩)
    have hh := h 1 (Or.inl rfl)
    have en : 1 ∉ T m r := fun h => h1 (mem_filter.mp h).1
    rw [erase_eq_of_notMem en] at hh
    change r ≤ 1 + wt ((T m r).erase u)
    rwa [erase_eq_of_notMem e]
  have ed : D m = ds (P m) := by
    ext d
    rw [mem_ds hp,ep,← Nat.prod_primeFactors_dvd_iff hm.ne']
    constructor
    · intro h
      have hd := (mem_filter.mp h).2
      exact ⟨hd.2,by rw [Nat.prod_primeFactors_of_squarefree hd.2]; exact hd.1⟩
    · rintro ⟨hs,hd⟩
      rw [Nat.prod_primeFactors_of_squarefree hs] at hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,Nat.le_of_dvd hm hd⟩,hd,hs⟩
  constructor
  · rw [ed]
    simpa only [erase_eq_of_notMem h1] using good 1 (Or.inl rfl)
  intro r hr h5
  have eq : (D m).filter (fun d => ¬ r ∣ d) = ds ((P m).erase r) := by
    rw [ed]
    ext d
    rw [mem_filter,mem_ds hp,mem_ds (fun p h => hp p (mem_erase.mp h).2),subset_erase]
    by_cases hd : Squarefree d
    · simp only [Nat.mem_primeFactors_of_ne_zero hd.ne_zero,hp r hr,true_and,and_assoc]
    · simp [hd]
  rw [eq]
  exact good r (Or.inr h5)
