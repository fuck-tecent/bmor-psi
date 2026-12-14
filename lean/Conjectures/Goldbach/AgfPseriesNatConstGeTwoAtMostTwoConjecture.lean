import Mathlib

open PowerSeries
namespace SplitSeries

abbrev S := PowerSeries ℕ

def Active (f : S) := ∃ i : ℕ, 0 < i ∧ 0 < coeff i f

theorem c0 (x y : S) : coeff 0 (x*y) = coeff 0 x * coeff 0 y := by
  simp only [coeff_zero_eq_constantCoeff, map_mul]

theorem term (x y : S) (i j : ℕ) :
    coeff i x * coeff j y ≤ coeff (i+j) (x*y) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 x * coeff p.2 y)
    (fun _ _ => Nat.zero_le _) (a := (i,j)) (by simp)

theorem hit {x y : S} {i j : ℕ} (hi : 0 < coeff i x) (hj : 0 < coeff j y) :
    0 < coeff (i+j) (x*y) := lt_of_lt_of_le (Nat.mul_pos hi hj) (term x y i j)

theorem firstHit {x y : S} {i : ℕ} (hi : 0 < coeff i x) (hj : 0 < coeff 0 y) :
    0 < coeff i (x*y) := by simpa using hit hi hj

theorem lastHit {x y : S} {j : ℕ} (hi : 0 < coeff 0 x) (hj : 0 < coeff j y) :
    0 < coeff j (x*y) := by simpa using hit hi hj

theorem origin {x y : S} {n : ℕ} (h : 0 < coeff n (x*y)) :
    ∃ a b : ℕ, a+b = n ∧ 0 < coeff a x ∧ 0 < coeff b y := by
  rw [coeff_mul] at h
  obtain ⟨⟨a,b⟩, hab, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  simp at hab hn
  exact ⟨a,b,hab, Nat.pos_of_ne_zero hn.1, Nat.pos_of_ne_zero hn.2⟩

theorem both {x y : S} {i : ℕ} (hi : 0 < i) (hx : 0 < coeff 0 x) (hy : 0 < coeff 0 y)
    (ha : 0 < coeff i x) (hb : 0 < coeff i y) : 2 ≤ coeff i (x*y) := by
  rw [coeff_mul]
  have ht := Finset.add_le_sum (s := Finset.HasAntidiagonal.antidiagonal i)
    (f := fun p : ℕ × ℕ => coeff p.1 x * coeff p.2 y)
    (i := (i,0)) (j := (0,i)) (fun _ _ => Nat.zero_le _)
    (by simp) (by simp) (by simp [hi.ne'])
  exact le_trans (Nat.add_le_add (Nat.mul_pos ha hy) (Nat.mul_pos hx hb)) ht

theorem constantUnit {x y : S} (h : ¬ Active x) (h1 : ∃ i, coeff i (x*y) = 1) :
    IsUnit x := by
  have hx : x = C (coeff 0 x) := by
    apply PowerSeries.ext
    intro i
    by_cases hi : i = 0
    · simp [hi]
    · have hz : coeff i x = 0 := by
        by_contra hne
        exact h ⟨i,Nat.pos_of_ne_zero hi,Nat.pos_of_ne_zero hne⟩
      rw [coeff_C, ite_eq_right hi, hz]
  obtain ⟨i, he⟩ := h1
  rw [hx, coeff_C_mul] at he
  rw [hx, (show coeff 0 x = 1 from (mul_eq_one.mp he).1), map_one]
  exact isUnit_one

theorem criterion {f : S} (h0 : 0 < coeff 0 f) (hf : Active f)
    (h1 : ∃ i, coeff i f = 1)
    (block : ∀ x y : S, 0 < coeff 0 x → 0 < coeff 0 y → Active x → Active y →
      f = x*y → False) : Irreducible f := by
  constructor
  · intro hu
    obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp hu
    have hc := congrArg (coeff 0) hy
    rw [coeff_zero_one, c0] at hc
    obtain ⟨i,hi,ha⟩ := hf
    have hz := firstHit ha (show 0 < coeff 0 y by rw [(show coeff 0 y = 1 from (mul_eq_one.mp hc.symm).2)]; decide)
    rw [← hy, coeff_one, ite_eq_right hi.ne'] at hz
    omega
  · intro x y he
    rw [he] at h1 h0
    rw [c0] at h0
    have hx0 : 0 < coeff 0 x := Nat.pos_of_ne_zero fun he => by simp [he] at h0
    have hy0 : 0 < coeff 0 y := Nat.pos_of_ne_zero fun he => by simp [he] at h0
    by_cases hx : Active x
    · by_cases hy : Active y
      · exact (block x y hx0 hy0 hx hy he).elim
      · exact Or.inr (constantUnit hy (by rwa [mul_comm]))
    · exact Or.inl (constantUnit hx h1)

theorem isolated {f : S} (h0 : 0 < coeff 0 f) (hf : Active f)
    (h1 : ∃ i, coeff i f = 1)
    (holes : ∀ i j : ℕ, 0 < i → 0 < j → ∃ n : ℕ, 0 < n ∧ 0 < coeff n f ∧
      coeff (n+i) f = 0 ∧ coeff (n+j) f = 0 ∧
      (∀ a, a < n → 0 < coeff a f → 2*a ≤ n) ∧
      (∀ a, 2*a = n → coeff a f ≤ 1)) : Irreducible f := by
  apply criterion h0 hf h1
  rintro x y hx hy ⟨i,hi,ha⟩ ⟨j,hj,hb⟩ rfl
  obtain ⟨n,hn,h,hi0,hj0,hl,hm⟩ := holes i j hi hj
  obtain ⟨a,b,hab,hu,hv⟩ := origin h
  by_cases hza : a = 0
  · have ht := hit ha hv
    rw [show i+b = n+i by omega, hi0] at ht
    omega
  by_cases hzb : b = 0
  · have ht := hit hu hb
    rw [show a+j = n+j by omega, hj0] at ht
    omega
  have hla := hl a (by omega) (firstHit hu hy)
  have hlb := hl b (by omega) (lastHit hx hv)
  have he : a = b := by omega
  subst b
  have ht := both (by omega) hx hy hu hv
  have hm' := hm a (by omega)
  omega

def Done (f : S) := Irreducible f ∨ ∃ g h : S, Irreducible g ∧ Irreducible h ∧ g+h=f

theorem partition (f : S) (h0 : 2 ≤ coeff 0 f) (w : ℕ → ℕ)
    (hw : ∀ i, 0 < i → w i ≤ coeff i f) :
    ∃ g h : S, g+h=f ∧ 0 < coeff 0 g ∧ coeff 0 h = 1 ∧
      ∀ i, 0 < i → coeff i g = w i ∧ coeff i h = coeff i f - w i := by
  let g : S := PowerSeries.mk fun i => if i=0 then coeff 0 f - 1 else w i
  let h : S := PowerSeries.mk fun i => if i=0 then 1 else coeff i f - w i
  refine ⟨g,h,?_,?_,?_,?_⟩
  · apply PowerSeries.ext
    intro i
    rw [map_add]
    simp only [g,h,coeff_mk]
    by_cases hi : i=0
    · subst i
      simp only [ite_true]
      omega
    · simp only [ite_eq_right hi]
      exact Nat.add_sub_of_le (hw i (by omega))
  · simp only [g, coeff_mk, ite_true]
    omega
  · simp only [h, coeff_mk, ite_true]
  · intro i hi
    simp only [g,h,coeff_mk,ite_eq_right hi.ne', and_self]

theorem topIrred {g : S} {n d : ℕ} (hg : 0 < coeff 0 g)
    (hn : 0 < n) (hn' : 0 < coeff n g) (hd : coeff d g = 1)
    (hu : ∀ i, n < i → coeff i g = 0)
    (hl : ∀ i, i < n → 0 < coeff i g → 2*i ≤ n)
    (hm : ∀ i, 2*i = n → coeff i g ≤ 1) : Irreducible g := by
  apply isolated hg ⟨n,hn,hn'⟩ ⟨d,hd⟩
  intro i j hi hj
  exact ⟨n,hn,hn',hu _ (by omega),hu _ (by omega),hl,hm⟩

theorem bounded (f : S) (h0 : 2 ≤ coeff 0 f)
    (n : ℕ) (hn : 0 < n) (hn' : 0 < coeff n f)
    (top : ∀ i, n < i → coeff i f = 0) : Done f := by
  classical
  obtain ⟨d,hd,hdf,hpos,hm⟩ :
      ∃ d : ℕ, 0 < d ∧ 0 < coeff d f ∧ (d=n ∨ 2*d=n) ∧
        ∀ i, 2*i=n → 0 < coeff i f → i=d := by
    by_cases hh : ∃ i, 2*i=n ∧ 0 < coeff i f
    · obtain ⟨i,hi,hfi⟩ := hh
      exact ⟨i,by omega,hfi,Or.inr hi,fun j hj _ => by omega⟩
    · exact ⟨n,hn,hn',Or.inl rfl,fun i hi hf => (hh ⟨i,hi,hf⟩).elim⟩
  let w := fun i : ℕ => if i=d then 1 else if 2*i<n ∨ i=n then coeff i f else 0
  have hw (i : ℕ) (_ : 0 < i) : w i ≤ coeff i f := by
    dsimp [w]
    split_ifs <;> subst_vars <;> omega
  obtain ⟨g,h,he,hg,hh,hs⟩ := partition f h0 w hw
  have gd : coeff d g = 1 := by simp only [(hs d hd).1,w,ite_true]
  have gn : 0 < coeff n g := by
    rw [(hs n hn).1]
    dsimp [w]
    split_ifs <;> omega
  have gu (i : ℕ) (hi : n < i) : coeff i g = 0 := by
    have := top i hi
    have := hw i (by omega)
    rw [(hs i (by omega)).1]
    omega
  have gl (i : ℕ) (hi : i < n) (hgi : 0 < coeff i g) : 2*i ≤ n := by
    by_contra hlt
    rw [(hs i (by omega)).1] at hgi
    dsimp [w] at hgi
    split_ifs at hgi <;> omega
  have gm (i : ℕ) (hi : 2*i=n) : coeff i g ≤ 1 := by
    by_cases hf : 0 < coeff i f
    · rw [hm i hi hf, gd]
    · rw [(hs i (by omega)).1]
      have := hw i (by omega)
      omega
  by_cases act : Active h
  · refine Or.inr ⟨g,h,topIrred hg hn gn gd gu gl gm,?_,he⟩
    apply criterion (by omega) act ⟨0,hh⟩
    rintro x y hx hy ⟨i,hi,ha⟩ ⟨j,hj,hb⟩ eq
    have rangeH (k : ℕ) (hk : 0 < k) (hc : 0 < coeff k h) :
        n ≤ 2*k ∧ k ≤ n ∧ (2*k=n → d=k) ∧ (k=n → d=k) := by
      rw [(hs k hk).2] at hc
      have hp : 0 < coeff k f := by omega
      have hkn : k ≤ n := le_of_not_gt fun hlt => hp.ne' (top k hlt)
      have hmid : 2*k=n → d=k := fun hmid => (hm k hmid hp).symm
      dsimp [w] at hc
      split_ifs at hc <;> omega
    have hri := rangeH i hi (eq.symm ▸ firstHit ha hy)
    have hrj := rangeH j hj (eq.symm ▸ lastHit hx hb)
    have hrs := rangeH (i+j) (by omega) (eq.symm ▸ hit ha hb)
    omega
  · have heq (i : ℕ) (hi : 0 < i) : coeff i f = coeff i g := by
      have hz : coeff i h = 0 := by
        by_contra hne
        exact act ⟨i,hi,Nat.pos_of_ne_zero hne⟩
      rw [← he,map_add,hz,add_zero]
    apply Or.inl
    apply topIrred (show 0 < coeff 0 f by omega) hn hn' ((heq d hd).trans gd)
      top
    · intro i hi hfi
      by_cases hz : 0 < i
      · rw [heq i hz] at hfi
        exact gl i hi hfi
      · omega
    · intro i hi
      rw [heq i (by omega)]
      exact gm i hi

theorem frequent {g : S} (hg : 0 < coeff 0 g) (h1 : ∃ i, coeff i g = 1)
    (hs : ∀ b : ℕ, ∃ n : ℕ, b < n ∧ 0 < coeff n g ∧
      ∀ i, n ≤ 2*i → i ≤ 2*n → i ≠ n → coeff i g = 0) :
    Irreducible g := by
  obtain ⟨k,hk,hk',_⟩ := hs 0
  apply isolated hg ⟨k,hk,hk'⟩ h1
  intro i j hi hj
  obtain ⟨n,hn,hn',hz⟩ := hs (i+j)
  refine ⟨n,by omega,hn',hz _ (by omega) (by omega) (by omega),
    hz _ (by omega) (by omega) (by omega),?_,?_⟩
  · intro a ha hp
    by_contra hh
    have := hz a (by omega) (by omega) (by omega)
    omega
  · intro a ha
    rw [hz a (by omega) (by omega) (by omega)]
    omega

theorem spaced (f : S) (unb : ∀ b : ℕ, ∃ i, b < i ∧ 0 < coeff i f) (k : ℕ) :
    ∃ r : ℕ → ℕ, (∀ m, 2*k+m < r m ∧ 0 < coeff (r m) f) ∧
      ∀ m l, m < l → 4*r m < r l := by
  choose u hu using unb
  let r : ℕ → ℕ := Nat.rec (u (2*k)) (fun _ a => u (4*a))
  have step (m : ℕ) : 4*r m < r (m+1) ∧ 0 < coeff (r (m+1)) f := hu (4*r m)
  refine ⟨r,?_,?_⟩
  · intro m
    induction m with
    | zero => exact hu (2*k)
    | succ m ih =>
      have := step m
      omega
  · intro m l hml
    induction l, hml using Nat.le_induction with
    | base => exact (step m).1
    | succ l _ ih =>
      have := step l
      omega

theorem unbounded (f : S) (h0 : 2 ≤ coeff 0 f) (hf : Active f)
    (unb : ∀ b : ℕ, ∃ i, b < i ∧ 0 < coeff i f) : Done f := by
  classical
  obtain ⟨k,hk,hkf⟩ := hf
  obtain ⟨r,hr,hsep⟩ := spaced f unb k
  let red := fun i : ℕ => ∃ m : ℕ, r m ≤ 2*i ∧ i ≤ 2*r m ∧
    (i = r m ↔ m % 2 = 0)
  let w := fun i : ℕ => if i=k then 1 else if red i then coeff i f else 0
  have hw (i : ℕ) (_ : 0 < i) : w i ≤ coeff i f := by
    dsimp [w]
    split_ifs <;> subst_vars <;> omega
  obtain ⟨g,h,he,hg,hh,hs⟩ := partition f h0 w hw
  have gk : coeff k g = 1 := by simp only [(hs k hk).1,w,ite_true]
  have localRule (m i : ℕ) (hl : r m ≤ 2*i) (hu : i ≤ 2*r m) :
      (i = r m ↔ m % 2 = 0) ↔ (red i) := by
    constructor
    · exact fun h => ⟨m,hl,hu,h⟩
    · rintro ⟨l,hl',hu',hloc⟩
      have eql : l=m := by
        rcases lt_trichotomy l m with hlt|eq|hgt
        · have := hsep l m hlt
          omega
        · exact eq
        · have := hsep m l hgt
          omega
      rwa [eql] at hloc
  have inRed (m i : ℕ) (hl : r m ≤ 2*i) (hu : i ≤ 2*r m)
      (ht : i = r m ↔ m % 2 = 0) :
      coeff i g = coeff i f ∧ coeff i h = 0 := by
    have := (hr m).1
    have hc := hs i (by omega)
    simp only [w,ite_eq_right (show i ≠ k by omega),
      ite_eq_left ((localRule m i hl hu).mp ht),Nat.sub_self] at hc
    exact hc
  have inBlue (m i : ℕ) (hl : r m ≤ 2*i) (hu : i ≤ 2*r m)
      (ht : ¬ (i = r m ↔ m % 2 = 0)) :
      coeff i g = 0 ∧ coeff i h = coeff i f := by
    have := (hr m).1
    have hc := hs i (by omega)
    simp only [w,ite_eq_right (show i ≠ k by omega),
      ite_eq_right (mt (localRule m i hl hu).mpr ht),Nat.sub_zero] at hc
    exact hc
  refine Or.inr ⟨g,h,frequent hg ⟨k,gk⟩ ?_,frequent (by omega) ⟨0,hh⟩ ?_,he⟩
  · intro b
    obtain ⟨hlt,hpos⟩ := hr (2*b)
    refine ⟨r (2*b),by omega,?_,?_⟩
    · rw [(inRed (2*b) _ (by omega) (by omega) (by omega)).1]
      exact hpos
    · intro i hl hu hne
      exact (inBlue (2*b) i hl hu (by omega)).1
  · intro b
    obtain ⟨hlt,hpos⟩ := hr (2*b+1)
    refine ⟨r (2*b+1),by omega,?_,?_⟩
    · rw [(inBlue (2*b+1) _ (by omega) (by omega) (by omega)).2]
      exact hpos
    · intro i hl hu hne
      exact (inRed (2*b+1) i hl hu (by omega)).2

end SplitSeries
open SplitSeries

theorem Conjectures.Goldbach.AgfPseriesNatConstGeTwoAtMostTwoConjecture : (by
  classical
  exact ∀ f : PowerSeries ℕ,
    2 ≤ PowerSeries.coeff 0 f →
    (∃ k : ℕ, 1 ≤ k ∧ PowerSeries.coeff k f ≠ 0) →
    (Irreducible f ∨ ∃ g h : PowerSeries ℕ, Irreducible g ∧ Irreducible h ∧ g + h = f)) := by
  intro f h0 hf
  change Done f
  obtain ⟨k,hk,hkf⟩ := hf
  by_cases hu : ∀ b : ℕ, ∃ i, b < i ∧ 0 < coeff i f
  · exact unbounded f h0 ⟨k,hk,Nat.pos_of_ne_zero hkf⟩ hu
  push Not at hu
  obtain ⟨b,hb⟩ := hu
  let P := fun i => 0 < coeff i f
  have hkb : k ≤ b := by
    by_contra! hlt
    have := hb k hlt
    omega
  have hpk : P k := Nat.pos_of_ne_zero hkf
  let n := Nat.findGreatest P b
  have ht (i : ℕ) (hi : n < i) : coeff i f = 0 := by
    by_cases hib : i ≤ b
    · have hnp : ¬ P i := Nat.findGreatest_is_greatest hi hib
      exact Nat.eq_zero_of_not_pos hnp
    · have := hb i (by omega)
      omega
  have hkn : k ≤ n := le_of_not_gt fun hlt => hkf (ht k hlt)
  exact bounded f h0 n (by omega) (Nat.findGreatest_spec hkb hpk) ht
