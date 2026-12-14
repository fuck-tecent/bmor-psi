import Mathlib

open Finset

private lemma cwNeg (x p : ℕ) (hp : 0 < p) : p ∣ x+(p-x % p) := by
  have h := (Nat.mod_modEq x p).add_right (p-x % p)
  rw [Nat.add_sub_of_le (Nat.mod_lt x hp).le] at h
  exact (h.dvd_iff (dvd_refl p)).mp (dvd_refl p)

theorem Conjectures.Erdos.CoprimeWindowsExactResidueModel : (by
  classical
  exact
    ∀ m : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 m →
      ((∀ B : ℕ, ∃ t > B, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (t+a) (t+b)) ↔
       (∀ p : ℕ, Nat.Prime p → p < m → ∃ r < p,
         (S.filter fun a => a % p=r).card ≤ 1))) := by
  intro m S hS
  constructor
  · intro hh p hp _
    obtain ⟨t,_,ht⟩ := hh 0
    let r := p-t % p
    have hd (a : ℕ) (ha : a % p = r % p) : p ∣ t+a :=
      (((show Nat.ModEq p a r from ha).add_left t).dvd_iff (dvd_refl p)).mpr
        (cwNeg t p hp.pos)
    refine ⟨r % p,Nat.mod_lt r hp.pos,card_le_one.mpr ?_⟩
    intro a ha b hb
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    by_contra h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd a ha',hd b hb'⟩) (ht a ha b hb h)
  intro h B
  let T := (range m).filter Nat.Prime
  have hp (p : ℕ) (ht : p ∈ T) := (mem_filter.mp ht).2
  have hx (p : ℕ) (ht : p ∈ T) := h p (hp p ht) (mem_range.mp (mem_filter.mp ht).1)
  choose! r hr hcard using hx
  obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset (fun p => p-r p) (fun p => p) T
    (fun p ht => (hp p ht).ne_zero)
    (fun p ht q hq hne => (Nat.coprime_primes (hp p ht) (hp q hq)).mpr hne)
  let Q := ∏ p ∈ T, p
  have hQ : 0 < Q := prod_pos fun p ht => (hp p ht).pos
  let t := x + (B+1)*Q
  refine ⟨t,by unfold t; nlinarith,?_⟩
  intro a ha b hb hne
  apply Nat.coprime_of_dvd
  intro p hpr hpa hpb
  have hl : p < m := by
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp (hS ha)
    obtain ⟨hb1,hb2⟩ := mem_Icc.mp (hS hb)
    rcases lt_or_gt_of_ne hne with h|h
    · have := Nat.le_of_dvd (by omega : 0 < (t+b)-(t+a)) (Nat.dvd_sub hpb hpa)
      omega
    · have := Nat.le_of_dvd (by omega : 0 < (t+a)-(t+b)) (Nat.dvd_sub hpa hpb)
      omega
  have he : p ∈ T := mem_filter.mpr ⟨mem_range.mpr hl,hpr⟩
  have hd : p ∣ (B+1)*Q := dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i) he) _
  have hm : Nat.ModEq p t (p-r p) := by
    simpa only [add_zero] using (hx p he).add (Nat.modEq_zero_iff_dvd.mpr hd)
  have htr : p ∣ t+r p := by
    rw [(hm.add_right (r p)).dvd_iff (dvd_refl p),Nat.sub_add_cancel (hr p he).le]
  have hmod (y : ℕ) (hy : p ∣ t+y) : y % p = r p := by
    have e := (Nat.ModEq.refl t).add_left_cancel
      ((Nat.modEq_zero_iff_dvd.mpr hy).trans (Nat.modEq_zero_iff_dvd.mpr htr).symm)
    exact Eq.trans (show y % p = r p % p from e) (Nat.mod_eq_of_lt (hr p he))
  exact hne (card_le_one.mp (hcard p he) a (mem_filter.mpr ⟨ha,hmod a hpa⟩)
    b (mem_filter.mpr ⟨hb,hmod b hpb⟩))
