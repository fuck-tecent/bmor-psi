import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SixWordEnvelope

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

theorem six_zero_level {q H B : ℕ} [NeZero q] (hH : 0 < H) (hHq : H ≤ q) (hB1 : 0 < B)
    (γ : ZMod q) (hγ : γ^2=1) (hB : ∀ n, 0 < n → n ≤ H^2 → n.divisors.card ≤ B) (s : Finset SixShifts)
    (hs : ∀ z ∈ s, z ∈ sixBox H ∧ sixConditions q γ z)
    (hz : (∀ z ∈ s, z.1.1*z.1.2=0) ∨ (∀ z ∈ s, z.2.1.1*z.2.1.2=0)) : (s.card : ℝ) ≤ 648*B*(H:ℝ)^2 := by
  let U := s.image Prod.fst
  let V (u : ShiftPair) := (rightSection s u).image Prod.fst
  let W (u v : ShiftPair) := rightSection (rightSection s u) v
  have hU {u : ShiftPair} (hu : u ∈ U) : ∃ v w, (u,v,w) ∈ s := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu; exact ⟨z.2.1,z.2.2,hz⟩
  have hV {u v : ShiftPair} (hv : v ∈ V u) : ∃ w, (u,v,w) ∈ s := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hv; exact ⟨z.2,mem_right_section.mp hz⟩
  have hW {u v w : ShiftPair} (hw : w ∈ W u v) : (u,v,w) ∈ s := mem_right_section.mp (mem_right_section.mp hw)
  have hUbox (u : ShiftPair) (hu : u ∈ U) : u ∈ pairBox H := by
    obtain ⟨v,w,h⟩ := hU hu; exact (six_box_pair (hs _ h).1).1
  have hVbox (u v : ShiftPair) (hv : v ∈ V u) : v ∈ pairBox H := by
    obtain ⟨w,h⟩ := hV hv; exact (six_box_pair (hs _ h).1).2.1
  have hWcard (u v : ShiftPair) (hv : v ∈ V u) : ((W u v).card : ℝ) ≤ 9 := by
    obtain ⟨w,h⟩ := hV hv
    apply six_zero_last (Nat.pos_of_ne_zero (NeZero.ne q)) hHq γ hγ u v _
      (fun w hw => ⟨(six_box_pair (hs _ (hW hw)).1).2.2,(hs _ (hW hw)).2⟩)
    exact hz.elim (fun hh => Or.inl (hh _ h)) (fun hh => Or.inr (hh _ h))
  have hcombine (X Y : ℝ) (hy : 0 ≤ Y) (hx : (U.card : ℝ) ≤ X) (hv : ∀ u, ((V u).card : ℝ) ≤ Y) :
      (s.card : ℝ) ≤ X*(Y*9) := by
    apply card_by_right_sections s X (Y*9) hx (by positivity)
    intro u _
    exact card_by_right_sections _ Y 9 (hv u) (by norm_num) (hWcard u)
  rcases hz with hau | hav
  · have hUc := zero_product_real hH U (fun u hu => by
      obtain ⟨v,w,h⟩ := hU hu
      exact ⟨hUbox _ hu,hau _ h⟩)
    have hVc (u : ShiftPair) : ((V u).card : ℝ) ≤ 12*B*H := by
      apply any_product_real hH hHq hB1 hB (V u) (hVbox u)
      intro v hv v' hv'
      obtain ⟨w,h⟩ := hV hv; obtain ⟨w',h'⟩ := hV hv'
      exact six_middle_product γ (hs _ h).2 (hs _ h').2
    exact (hcombine _ _ (by positivity) hUc hVc).trans_eq (by ring)
  · have hVc (u : ShiftPair) : ((V u).card : ℝ) ≤ 6*H := zero_product_real hH _ (fun v hv => by
      obtain ⟨w,h⟩ := hV hv
      exact ⟨hVbox _ _ hv,hav _ h⟩)
    have hγu : IsUnit γ := isUnit_of_mul_isUnit_left (by rw [← sq,hγ]; exact isUnit_one : IsUnit (γ*γ))
    have hprod (u : ShiftPair) (hu : u ∈ U) : γ*((u.1 : ZMod q)*(u.2 : ZMod q)-1)=1 := by
      obtain ⟨v,w,h⟩ := hU hu
      have he := (hs _ h).2.1
      have hzp := hav _ h
      change 1-(v.1:ZMod q)*(v.2:ZMod q) = γ*((u.1:ZMod q)*(u.2:ZMod q)-1) at he
      have h0 : (v.1:ZMod q)*(v.2:ZMod q)=0 := by exact_mod_cast congrArg (fun z : ℤ => (z : ZMod q)) hzp
      rwa [h0,sub_zero,eq_comm] at he
    have hUc : (U.card : ℝ) ≤ 12*B*H := by
      apply any_product_real hH hHq hB1 hB U hUbox
      intro u hu v hv
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      push_cast
      exact sub_left_inj.mp (hγu.mul_right_inj.mp ((hprod u hu).trans (hprod v hv).symm))
    exact (hcombine _ _ (by positivity) hUc hVc).trans_eq (by ring)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

/-- Six alternating steps in a centered box of radius at most the modulus. -/
theorem six_word_count_bounded {q H B : ℕ} [NeZero q] (hH : 0 < H) (hHq : H ≤ q) (hB1 : 0 < B)
    (γ : ZMod q) (hγ : γ^2=1) (hB : ∀ n, 0 < n → n ≤ H^2 → n.divisors.card ≤ B) (s : Finset SixShifts)
    (hs : ∀ z ∈ s, z ∈ sixBox H ∧ sixConditions q γ z) :
    (s.card : ℝ) ≤ 2000*(B:ℝ)^2*(q.divisors.card:ℝ)^2*(H:ℝ)^2*(1+(H:ℝ)^2/q) := by
  let u0 (z : SixShifts) := z.1.1*z.1.2=0
  let v0 (z : SixShifts) := z.2.1.1*z.2.1.2=0
  let A := s.filter u0
  let R := s.filter fun z => ¬u0 z
  let D := R.filter v0
  let G := R.filter fun z => ¬v0 z
  let T := (q.divisors.card:ℝ)
  let E := (H:ℝ)^2*(1+(H:ℝ)^2/q)
  let g (z : SixShifts) := q.gcd (1-z.2.1.1*z.2.1.2).natAbs
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hHR : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hBR : 1 ≤ (B:ℝ) := by exact_mod_cast hB1
  have hqτ : 0 < q.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩⟩
  have hT : 1 ≤ T := by change (1:ℝ) ≤ (q.divisors.card:ℝ); exact_mod_cast hqτ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hH2 : (H:ℝ)^2 ≤ E := le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  have hcA : (A.card:ℝ) ≤ 648*B*(H:ℝ)^2 := six_zero_level hH hHq hB1 γ hγ hB A
    (fun z hz => hs z (Finset.mem_filter.mp hz).1) (Or.inl (fun _ hz => (Finset.mem_filter.mp hz).2))
  have hcD : (D.card:ℝ) ≤ 648*B*(H:ℝ)^2 := six_zero_level hH hHq hB1 γ hγ hB D
    (fun z hz => hs z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1) (Or.inr (fun _ hz => (Finset.mem_filter.mp hz).2))
  have hc (d : ℕ) (hd : d ∈ q.divisors) : ((G.filter fun z => g z=d).card:ℝ) ≤ 600*(B:ℝ)^2*T*E := by
    have hdq := Nat.dvd_of_mem_divisors hd
    have hd0 := Nat.pos_of_mem_divisors hd
    have hh := six_good_level hdq hHq γ hγ hB (G.filter fun z => g z=d) (fun z hz => by
      obtain ⟨hg,he⟩ := Finset.mem_filter.mp hz
      obtain ⟨hr,hv⟩ := Finset.mem_filter.mp hg
      obtain ⟨hm,hu⟩ := Finset.mem_filter.mp hr
      exact ⟨(hs z hm).1,(hs z hm).2,he,hu,hv⟩)
    exact hh.trans ((six_level_envelope hqR hHR (by exact_mod_cast hHq) (by exact_mod_cast hd0)
      (by exact_mod_cast Nat.le_of_dvd hq hdq) hBR hT).trans_eq (by dsimp only [E,T]; ring))
  have hGcount : (G.card:ℝ) = ∑ d ∈ q.divisors, ((G.filter fun z => g z=d).card:ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun z _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩) :
      G.card = ∑ d ∈ q.divisors,(G.filter fun z => g z=d).card)
  have hG : (G.card:ℝ) ≤ 600*(B:ℝ)^2*T^2*E := by
    calc
      _ ≤ ∑ _d ∈ q.divisors, 600*(B:ℝ)^2*T*E := hGcount.trans_le (Finset.sum_le_sum hc)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; change T*(600*(B:ℝ)^2*T*E) = _; ring
  have hsplit : A.card+(D.card+G.card)=s.card := by
    have hr : D.card+G.card=R.card := Finset.card_filter_add_card_filter_not ..
    rw [hr]; exact Finset.card_filter_add_card_filter_not ..
  have hBT : (B:ℝ) ≤ (B:ℝ)^2*T^2 := (le_self_pow₀ hBR (by decide)).trans
    (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hT))
  have hzcmp : 648*(B:ℝ)*(H:ℝ)^2 ≤ 648*(B:ℝ)^2*T^2*E := by
    calc
      _ ≤ 648*((B:ℝ)^2*T^2)*E := mul_le_mul (mul_le_mul_of_nonneg_left hBT (by norm_num)) hH2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  rw [← hsplit,Nat.cast_add,Nat.cast_add]
  calc
    _ ≤ (648*(B:ℝ)^2*T^2*E)+(648*(B:ℝ)^2*T^2*E+600*(B:ℝ)^2*T^2*E) := by
      exact add_le_add (hcA.trans hzcmp) (add_le_add (hcD.trans hzcmp) hG)
    _ = 1896*((B:ℝ)^2*T^2*E) := by ring
    _ ≤ 2000*((B:ℝ)^2*T^2*E) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by dsimp only [T,E]; ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

def shiftResidue (q : ℕ) (x : ℤ) : ℤ := ((x:ZMod q).val : ℤ)
def reducePair (q : ℕ) (u : ShiftPair) : ShiftPair := (shiftResidue q u.1,shiftResidue q u.2)
def reduceSix (q : ℕ) (z : SixShifts) : SixShifts := (reducePair q z.1,reducePair q z.2.1,reducePair q z.2.2)

theorem shift_residue_cast (q : ℕ) [NeZero q] (x : ℤ) : ((shiftResidue q x : ℤ):ZMod q)=(x:ZMod q) := by
  simp only [shiftResidue,Int.cast_natCast,ZMod.natCast_zmod_val]

theorem six_reduction (q : ℕ) [NeZero q] (γ : ZMod q) (z : SixShifts) :
    reduceSix q z ∈ sixBox q ∧ (sixConditions q γ (reduceSix q z) ↔ sixConditions q γ z) := by
  have h (x : ℤ) : shiftResidue q x ∈ symmetricInterval q := by
    apply symmetricInterval_iff.mpr
    exact (ZMod.val_lt (x:ZMod q)).le
  exact ⟨by simp only [reduceSix,reducePair,sixBox,pairBox,Finset.mem_product,h,and_self],
    by simp only [sixConditions,reduceSix,reducePair,shift_residue_cast]⟩

theorem six_reduction_fiber {q H : ℕ} [NeZero q] (s : Finset SixShifts) (u : SixShifts)
    (hs : s ⊆ sixBox H) : ((s.filter fun z => reduceSix q z=u).card : ℝ) ≤ (1+2*(H:ℝ)/q)^6 := by
  let L (y : ℤ) := (symmetricInterval H).filter fun x => shiftResidue q x=y
  let P (w : ShiftPair) := L w.1 ×ˢ L w.2
  let F := s.filter fun z => reduceSix q z=u
  let R := 1+2*(H:ℝ)/q
  have hR : 0≤R := by dsimp only [R]; positivity
  have hc (y : ℤ) : ((L y).card:ℝ) ≤ R := by
    apply residue_class_size_real q H (L y) (Finset.filter_subset ..)
    intro x hx x' hx'
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    have he : shiftResidue q x = shiftResidue q x' := (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
    simpa only [shift_residue_cast] using congrArg (fun t : ℤ => (t:ZMod q)) he
  have hcP (w : ShiftPair) : ((P w).card:ℝ) ≤ R^2 := by
    simp only [P, Finset.card_product,Nat.cast_mul,sq]
    exact mul_le_mul (hc _) (hc _) (Nat.cast_nonneg _) hR
  have hsub : F ⊆ (P u.1 ×ˢ (P u.2.1 ×ˢ P u.2.2)) := by
    intro z hz
    obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hz
    rw [← he]
    have hzs := hs hmem
    simp only [sixBox,pairBox,Finset.mem_product] at hzs
    simpa only [P,L,reduceSix,reducePair,Finset.mem_product,Finset.mem_filter,true_and,and_true] using hzs
  have hh : (F.card:ℝ) ≤ ((P u.1).card:ℝ)*(((P u.2.1).card:ℝ)*((P u.2.2).card:ℝ)) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans_eq (by simp only [Finset.card_product]))
  change (F.card : ℝ) ≤ R^6
  calc
    _ ≤ _ := hh
    _ ≤ R^2*(R^2*R^2) := by gcongr <;> apply hcP
    _ = _ := by ring

end BlomerPascadiResearch

end
