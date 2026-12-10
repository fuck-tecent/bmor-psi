import Mathlib
open Finset
namespace WangLogWallCount
private noncomputable def band (X y : ℕ) (c b h : ℝ) := (Icc 1 X).filter (fun n =>
  y ∣ n ∧ |b-c*Real.log (n:ℝ)| ≤ h)
private lemma bandCount (X y : ℕ) (a c b h : ℝ) (hy : 0 < y) (ha : 0 < a) (hc : a ≤ c) (hh : 0 ≤ h) :
    ((band X y c b h).card:ℝ) ≤ 1 + (2*h*(X:ℝ)/a)/(y:ℝ) := by
  classical
  let B := band X y c b h
  rcases B.eq_empty_or_nonempty with he|hne
  · change (B.card:ℝ) ≤ _
    rw [he]; simp; positivity
  let p := B.min' hne
  let q := B.max' hne
  have hp : p ∈ B := B.min'_mem hne
  have hq : q ∈ B := B.max'_mem hne
  have hp' := mem_filter.mp hp
  have hq' := mem_filter.mp hq
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp'.1).1
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (mem_Icc.mp hq'.1).1
  have hqX : (q:ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hq'.1).2
  have hpq : p ≤ q := B.min'_le _ hq
  have hy' : 0 < (y:ℝ) := by exact_mod_cast hy
  have diff0 : 0 ≤ Real.log q-Real.log p := sub_nonneg.mpr (Real.log_le_log hp0 (by exact_mod_cast hpq))
  have lg : (q:ℝ)-(p:ℝ) ≤ (X:ℝ)*(Real.log q-Real.log p) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    rw [Real.log_div hp0.ne' hq0.ne'] at hlog
    have hh' := mul_le_mul_of_nonneg_right hlog hq0.le
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ hq0.ne',one_mul] at hh'
    nlinarith only [hh',mul_nonneg (sub_nonneg.mpr hqX) diff0]
  have logwidth : a*(Real.log q-Real.log p) ≤ 2*h := by
    nlinarith only [(abs_le.mp hp'.2.2).2,(abs_le.mp hq'.2.2).1,
      mul_nonneg (sub_nonneg.mpr hc) diff0]
  have diameter : (q:ℝ)-(p:ℝ) ≤ 2*h*X/a := (le_div_iff₀ ha).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right lg ha.le,
      mul_le_mul_of_nonneg_right logwidth (Nat.cast_nonneg (α:=ℝ) X)])
  have count : B.card ≤ (Icc (p/y) (q/y)).card := by
    apply card_le_card_of_injOn (fun n : ℕ => n/y)
    · intro n hn
      exact mem_Icc.mpr ⟨Nat.div_le_div_right (B.min'_le _ hn),Nat.div_le_div_right (B.le_max' _ hn)⟩
    · intro n hn m hm eq
      have en := Nat.div_mul_cancel (mem_filter.mp hn).2.1
      have em := Nat.div_mul_cancel (mem_filter.mp hm).2.1
      exact en.symm.trans ((congrArg (·*y) eq).trans em)
  rw [Nat.card_Icc] at count
  have md : p/y ≤ q/y := Nat.div_le_div_right hpq
  have hcount := Nat.mul_le_mul_right y (show B.card+p/y ≤ q/y+1 by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.div_mul_cancel hp'.2.1,Nat.div_mul_cancel hq'.2.1,one_mul] at hcount
  have hreal : (B.card:ℝ)*y+p ≤ (q:ℝ)+y := by exact_mod_cast hcount
  change (B.card:ℝ) ≤ _
  rw [←sub_le_iff_le_add'] 
  apply (le_div_iff₀ hy').2
  linarith only [hreal,diameter]
end WangLogWallCount
open WangLogWallCount
theorem Conjectures.Goldbach.AlpogeWangComparisonLogWallIntegerCount : (by
  classical
  exact
    let wallHit := fun (X : ℕ) (a h : ℝ)
        (walls cutoffs : Finset ℝ) (n : ℕ) =>
      (∃ b ∈ cutoffs, |Real.log ((n : ℝ)/(X : ℝ))-b| ≤ h) ∨
      (∃ c ∈ walls, a ≤ c ∧ c ≤ 1-a ∧
        ∃ d ∈ n.divisors, |Real.log (d : ℝ)-c*Real.log (n : ℝ)| ≤ h)
    let exceptional := fun (X : ℕ) (a h : ℝ) (walls cutoffs : Finset ℝ) =>
      ((Finset.Icc 1 X).filter (fun (n : ℕ) =>
        (X : ℝ)/4 ≤ (n : ℝ) ∧ wallHit X a h walls cutoffs n))
    ∀ a : ℝ, 0 < a → a ≤ 1/2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (X : ℕ) (h : ℝ) (walls cutoffs : Finset ℝ),
          4 ≤ X → 0 ≤ h → h ≤ a →
          ((exceptional X a h walls cutoffs).card : ℝ) ≤
            C*((walls.card : ℝ)+(cutoffs.card : ℝ))*
              (h*(X : ℝ)*(1+Real.log (X : ℝ))+Real.sqrt (X : ℝ))) := by
  classical
  intro wallHit exceptional a ha ha2
  refine ⟨2+4/a,by positivity,?_⟩
  intro X h walls cuts hX hh hha
  let D := Icc 1 (Nat.sqrt X)
  let Q := 2*h*(X:ℝ)/a
  let L := 1+Real.log (X:ℝ)
  let V := h*(X:ℝ)*L+Real.sqrt X
  let K := 2+4/a
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hx : 0 < (X:ℝ) := zero_lt_one.trans_le hx1
  have hlog := Real.log_nonneg hx1
  have hroot : 1 ≤ Real.sqrt X := (Real.one_le_sqrt).2 hx1
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hsum : (∑ y ∈ D,(y:ℝ)⁻¹) ≤ L := calc
    _ ≤ ∑ y ∈ Icc 1 X,(y:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg
      (fun y hy => mem_Icc.mpr ⟨(mem_Icc.mp hy).1,(mem_Icc.mp hy).2.trans (Nat.sqrt_le_self X)⟩)
      (fun _ _ _ => by positivity)
    _ ≤ L := by simpa only [L,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
  let bands := fun c => D.biUnion (fun y => band X y c (Real.log y) h)
  have bandsize (c) (hc : a ≤ c) : ((bands c).card:ℝ) ≤ Real.sqrt X+Q*L := calc
    _ ≤ ∑ y ∈ D,((band X y c (Real.log y) h).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ y ∈ D,(1+Q/(y:ℝ)) := sum_le_sum fun y hy => bandCount X y a c (Real.log y) h (mem_Icc.mp hy).1 ha hc hh
    _ = (Nat.sqrt X:ℝ)+Q*∑ y ∈ D,(y:ℝ)⁻¹ := by rw [sum_add_distrib,mul_sum]; simp [D,div_eq_mul_inv,Nat.card_Icc]
    _ ≤ _ := add_le_add Real.nat_sqrt_le_real_sqrt (mul_le_mul_of_nonneg_left hsum hQ)
  have budget : 2*(Real.sqrt X+Q*L) ≤ K*V := by
    dsimp only [K,V,Q]
    simp only [div_eq_mul_inv]
    nlinarith only [mul_nonneg (inv_nonneg.mpr ha.le) (Real.sqrt_nonneg (X:ℝ)),
      mul_nonneg (mul_nonneg hh hx.le) (zero_le_one.trans hL)]
  let wall := fun c => if a ≤ c ∧ c ≤ 1-a then bands c ∪ bands (1-c) else ∅
  have wallsize (c) : ((wall c).card:ℝ) ≤ K*V := by
    have hv : 0 ≤ V := by dsimp only [V]; positivity
    dsimp only [wall]
    split_ifs with hc
    · have hU : (((bands c ∪ bands (1-c)).card):ℝ) ≤ ((bands c).card:ℝ)+(bands (1-c)).card := by exact_mod_cast card_union_le ..
      have h' := hU.trans (add_le_add (bandsize c hc.1) (bandsize (1-c) (by linarith [hc.2])))
      exact h'.trans (by linarith only [budget])
    · simpa using mul_nonneg (show 0 ≤ K by dsimp only [K]; positivity) hv
  let cut := fun b => band X 1 1 (Real.log X+b) h
  have cutsize (b) : ((cut b).card:ℝ) ≤ K*V := by
    have entry := bandCount X 1 a 1 (Real.log X+b) h (by decide) ha (by linarith) hh
    have ql := mul_le_mul_of_nonneg_left hL hQ
    calc
      _ ≤ 1+Q := by simpa only [cut,Nat.cast_one,div_one,Q] using entry
      _ ≤ 2*(Real.sqrt X+Q*L) := by nlinarith only [hroot,ql,hQ]
      _ ≤ _ := budget
  have incl : exceptional X a h walls cuts ⊆ (walls.biUnion wall) ∪ (cuts.biUnion cut) := by
    intro n hn
    obtain ⟨hn,_,hcut|hwall⟩ := mem_filter.mp hn
    · obtain ⟨b,hb,he⟩ := hcut
      refine mem_union_right _ (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hn,one_dvd _,?_⟩⟩)
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      rw [Real.log_div hn'.ne' hx.ne'] at he
      rw [one_mul,show Real.log X+b-Real.log n = -(Real.log n-Real.log X-b) by ring,abs_neg]
      exact he
    · obtain ⟨c,hc,ca,cb,d,hd,he⟩ := hwall
      have hnpos : 0 < n := (mem_Icc.mp hn).1
      obtain ⟨e,hde⟩ := Nat.mem_divisors.mp hd |>.1
      have dp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hnpos
      have ep : 0 < e := by
        by_contra! hn'
        have he0 : e=0 := by omega
        rw [he0,mul_zero] at hde
        omega
      have hs := Nat.sqrt_le_sqrt (mem_Icc.mp hn).2
      refine mem_union_left _ (mem_biUnion.mpr ⟨c,hc,?_⟩)
      dsimp only [wall]; rw [if_pos ⟨ca,cb⟩]
      rcases Nat.le_sqrt_of_eq_mul hde with h|h
      · exact mem_union_left _ (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dp,h.trans hs⟩,
          mem_filter.mpr ⟨hn,(Nat.mem_divisors.mp hd).1,he⟩⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨e,mem_Icc.mpr ⟨ep,h.trans hs⟩,
          mem_filter.mpr ⟨hn,⟨d,hde.trans (Nat.mul_comm ..)⟩,?_⟩⟩)
        have hl : Real.log n = Real.log d+Real.log e := by
          rw [hde,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
        rw [show Real.log e-(1-c)*Real.log n = -(Real.log d-c*Real.log n) by linarith [hl],abs_neg]
        exact he
  have cnt (s : Finset ℝ) (t : ℝ → Finset ℕ) (ht : ∀ i, ((t i).card:ℝ) ≤ K*V) :
      ((s.biUnion t).card:ℝ) ≤ (s.card:ℝ)*(K*V) := calc
    _ ≤ ∑ i ∈ s,((t i).card:ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ s,K*V := sum_le_sum fun i _ => ht i
    _ = _ := by simp
  calc
    _ ≤ ((((walls.biUnion wall) ∪ (cuts.biUnion cut)).card):ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ((walls.biUnion wall).card:ℝ)+((cuts.biUnion cut).card:ℝ) := by exact_mod_cast card_union_le ..
    _ ≤ (walls.card:ℝ)*(K*V)+(cuts.card:ℝ)*(K*V) := add_le_add (cnt _ _ wallsize) (cnt _ _ cutsize)
    _ = _ := by dsimp only [K,V,L]; ring

