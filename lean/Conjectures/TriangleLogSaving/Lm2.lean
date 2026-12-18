import Mathlib

/- Work with the scaled factorial moments. Two consecutive pairs of roots
give the supporting polynomials for the two possible types of minimizer. -/
noncomputable section
namespace SupportFive

def Law (p : ℕ → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ HasSum (fun i : ℕ => (i:ℝ)*p i) 1
def F (p : ℕ → ℝ) (k : ℕ) (x : ℝ) := HasSum (fun i => (i.choose k:ℝ)*p i) x
def S (b C : ℝ) := {v : ℝ | ∃ p, Law p ∧ v = 1-p 0 ∧
 (∃ x ≤ (1:ℝ), F p 2 x) ∧ (∃ x ≥ b, F p 3 x) ∧ (∃ x ≤ C, F p 4 x)}
def S' (b C : ℝ) := {v : ℝ | ∃ p, Law p ∧ v = 1-p 0 ∧
 (∃ x ≤ (1:ℝ), F p 2 x) ∧ (∃ x ≥ b, F p 3 x) ∧ (∃ x ≤ C, F p 4 x) ∧
 ∃ T : Finset ℕ, T.card ≤ 5 ∧ ∀ i, i ∉ T → p i = 0}

lemma subset (b C : ℝ) : S' b C ⊆ S b C := by
  rintro v ⟨p,h,hv,h₂,h₃,h₄,_⟩
  exact ⟨p,h,hv,h₂,h₃,h₄⟩

lemma ident {n k : ℕ} : ((n.choose (k+1):ℝ))*((k:ℝ)+1) =
    (n.choose k:ℝ)*((n:ℝ)-k) := by
  by_cases h : k ≤ n
  · have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n k)
    simpa [Nat.cast_sub h] using e
  · simp [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma c3 (n : ℕ) : (n.choose 3:ℝ) = n*(n-1:ℝ)*(n-2:ℝ)/6 := by
  have h := ident (n:=n) (k:=2)
  rw [Nat.cast_choose_two] at h
  norm_num at h
  linarith
lemma c4 (n : ℕ) : (n.choose 4:ℝ) = n*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ)/24 := by
  have h := ident (n:=n) (k:=3)
  rw [c3] at h
  norm_num at h
  linarith

lemma pair (n k : ℕ) : 0 ≤ ((n:ℝ)-k)*(n-k-1) := by
  rcases le_or_gt n k with h|h
  · have hv : (n:ℝ) ≤ k := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hv : (k:ℝ)+1 ≤ n := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)

variable {v b C : ℝ}

lemma bridge (h : v ∈ S b C) (a d e f g : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (he : e ≤ 0)
    (hpol : ∀ n : ℕ, 0 < n → 0 ≤
      a*n*(n-1:ℝ)*(n-2:ℝ)*(n-3:ℝ) + e*n*(n-1:ℝ)*(n-2:ℝ) +
      d*n*(n-1:ℝ) + f*n + g) :
    0 ≤ a*(24*C)+e*(6*b)+d*2+f+g*v := by
  obtain ⟨p,hp,rfl,⟨x,hx,h2⟩,⟨y,hy,h3⟩,⟨z,hz,h4⟩⟩ := h
  unfold F at h2 h3 h4
  have hh := ((((h4.mul_left (24*a)).add (h3.mul_left (6*e))).add
    (h2.mul_left (2*d))).add (hp.2.2.mul_left f)).add
      ((hp.2.1.sub (hasSum_ite_eq 0 (p 0))).mul_left g)
  have hn := hh.nonneg (by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    simp only [ite_eq_right hn,sub_zero,c4,c3,Nat.cast_choose_two]
    convert mul_nonneg (hpol n (Nat.pos_of_ne_zero hn)) (hp.1 n) using 1
    ring)
  linarith only [hn,mul_le_mul_of_nonneg_left hx hd,mul_le_mul_of_nonneg_left hz ha,
    mul_le_mul_of_nonpos_left hy he]

lemma cnonneg (h : v ∈ S b C) : 0 ≤ C := by
  obtain ⟨p,hp,_,_,_,z,hz,h4⟩ := h
  exact le_trans (HasSum.nonneg (fun n => mul_nonneg (by positivity) (hp.1 n)) h4) hz

lemma low (h : v ∈ S b C) : 1/3 ≤ v := by
  have hi := bridge h 0 1 0 (-4) 6 le_rfl zero_le_one le_rfl (by
    intro n _
    have hh := pair n 2
    push_cast at hh
    linarith only [hh])
  linarith

lemma constraint (h : v ∈ S b C) {k : ℕ} (hk : 3 ≤ (k:ℝ)) :
    0 ≤ 24*C - (2*k-4)*(6*b) + (k-1:ℝ)*(k-2:ℝ)*2 := by
  have hi := bridge h 1 ((k-1:ℝ)*(k-2:ℝ)) (-(2*k-4)) 0 0 zero_le_one
    (mul_nonneg (by linarith) (by linarith)) (by linarith) (by
      intro n _
      have hh := mul_nonneg (pair n 0) (pair n k)
      push_cast at hh
      linarith only [hh])
  linarith only [hi]

lemma lowerOne (h : v ∈ S b C) {k : ℕ} (hk : 3 ≤ (k:ℝ)) :
    0 ≤ 24*C - (2*k-2)*(6*b) + k*(k+1:ℝ)*(2*v) := by
  have hi := bridge h 1 (k*(k+1:ℝ)) (-(2*k-2)) (-2*k*(k+1)) (2*k*(k+1))
    zero_le_one (by positivity) (by linarith) (by
      intro n _
      have hh := mul_nonneg (pair n 1) (pair n k)
      push_cast at hh
      linarith only [hh])
  linarith only [hi]

lemma lowerTwo (h : v ∈ S b C) (k : ℕ) :
    0 ≤ 24*C - 2*k*(6*b-2) + k*(k+1:ℝ)*(6*v-2) := by
  have hi := bridge h 1 (4*k+k*(k+1:ℝ)) (-2*k) (-4*k-4*k*(k+1)) (6*k*(k+1))
    zero_le_one (by positivity) (by simp) (by
      intro n _
      have hh := mul_nonneg (pair n 2) (pair n k)
      push_cast at hh
      linarith only [hh])
  linarith only [hi]

def atom (i : ℕ) (z : ℝ) (x : ℕ) : ℝ := if x=i then z else 0
lemma atom_sum (f : ℕ → ℝ) (i : ℕ) (z : ℝ) :
    HasSum (fun x => f x * atom i z x) (f i*z) := by
  simpa [atom] using (hasSum_single (f := fun x => f x * atom i z x) i
    (fun x h => by simp [atom,h]))

lemma put (j l k r : ℕ) (hj : 0 < j) (hl : 0 < l) (hk : 0 < k) (hr : 0 < r)
    (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hm : j*x+l*y+k*z+r*w = 1)
    (h2 : j*(j-1:ℝ)*x+l*(l-1:ℝ)*y+k*(k-1:ℝ)*z+r*(r-1:ℝ)*w ≤ 2)
    (h3 : j*(j-1:ℝ)*(j-2:ℝ)*x+l*(l-1:ℝ)*(l-2:ℝ)*y+
      k*(k-1:ℝ)*(k-2:ℝ)*z+r*(r-1:ℝ)*(r-2:ℝ)*w ≥ 6*b)
    (h4 : j*(j-1:ℝ)*(j-2:ℝ)*(j-3:ℝ)*x+l*(l-1:ℝ)*(l-2:ℝ)*(l-3:ℝ)*y+
      k*(k-1:ℝ)*(k-2:ℝ)*(k-3:ℝ)*z+r*(r-1:ℝ)*(r-2:ℝ)*(r-3:ℝ)*w ≤ 24*C) :
    x+y+z+w ∈ S' b C := by
  let a := 1-(x+y+z+w)
  have ha : 0 ≤ a := by
    unfold a
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith only [hm,mul_le_mul_of_nonneg_right hj' hx,mul_le_mul_of_nonneg_right hl' hy,
      mul_le_mul_of_nonneg_right hk' hz,mul_le_mul_of_nonneg_right hr' hw]
  let p := fun i => atom 0 a i + atom j x i + atom l y i + atom k z i + atom r w i
  have hs (f : ℕ → ℝ) : HasSum (fun i => f i*p i)
      (f 0*a+f j*x+f l*y+f k*z+f r*w) := by
    simpa only [p,mul_add] using ((((atom_sum f 0 a).add (atom_sum f j x)).add
      (atom_sum f l y)).add (atom_sum f k z)).add (atom_sum f r w)
  refine ⟨p,⟨?_,?_,?_⟩,?_,⟨_,?_,hs (fun n => n.choose 2)⟩,
    ⟨_,?_,hs (fun n => n.choose 3)⟩,⟨_,?_,hs (fun n => n.choose 4)⟩,
    {0,j,l,k,r},?_,?_⟩
  · intro i
    unfold p atom
    split_ifs <;> positivity
  · convert hs (fun _ => 1) using 1
    · simp
    · unfold a; ring
  · simpa [hm] using hs (fun n => n)
  · simp [p,atom,ne_of_lt hj,ne_of_lt hl,ne_of_lt hk,ne_of_lt hr,a]
  · simp only [Nat.cast_choose_two,Nat.cast_zero]
    linarith only [h2]
  · simp only [c3,Nat.cast_zero]
    linarith only [h3]
  · simp only [c4,Nat.cast_zero]
    linarith only [h4]
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))))
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [p,atom,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.1,hi.2.2.2.2]

def wins (b C v : ℝ) := v ∈ S' b C ∧ ∀ u ∈ S b C, v ≤ u

lemma basecase (hb : b ≤ 1/3) (hc : 0 ≤ C) : wins b C (1/3) := by
  refine ⟨?_,fun _ h => low h⟩
  have hh := put (b:=b) (C:=C) 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
    0 (1/3) 0 0 le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num; linarith) (by norm_num; linarith)
  simpa using hh

def gap (B A k : ℝ) := A-(2*k-3)*B+k*(k-1)

set_option maxHeartbeats 1600000 in
lemma oneCase (h : v ∈ S b C) {k : ℕ} (hk : 3 ≤ (k:ℝ))
    (hl : (k-3:ℝ)*(6*b) ≤ 24*C) (hr : 24*C ≤ (k-2:ℝ)*(6*b))
    (hg : gap (6*b) (24*C) k ≤ 0) :
    wins b C (((2*k-2:ℝ)*(6*b)-24*C)/(2*k*(k+1))) := by
  have kp : 0 < (k:ℝ) := by linarith
  have k1 : 0 < (k:ℝ)-1 := by linarith
  have k2 : 0 < (k:ℝ)-2 := by linarith
  have hy := constraint h hk
  unfold gap at hg
  constructor
  · let x := ((2*k-3:ℝ)*(6*b)-24*C-k*(k-1))/(k*(k-1:ℝ))
    let y := (24*C-(2*k-4:ℝ)*(6*b)+2*(k-1)*(k-2))/(2*(k-2)*(k-1))
    let z := ((k-2:ℝ)*(6*b)-24*C)/(k*(k-2)*(k-1))
    let w := (24*C-(k-3:ℝ)*(6*b))/(k*(k-1)*(k+1))
    have hx : 0 ≤ x := div_nonneg (by linarith only [hg]) (by positivity)
    have hy' : 0 ≤ y := div_nonneg (by linarith only [hy]) (by positivity)
    have hz : 0 ≤ z := div_nonneg (by linarith only [hr]) (by positivity)
    have hw : 0 ≤ w := div_nonneg (by linarith only [hl]) (by positivity)
    convert put (b:=b) (C:=C) 1 2 k (k+1) (by decide) (by decide)
      (by exact_mod_cast kp) (by omega) x y z w hx hy' hz hw
      (by unfold x y z w; push_cast; field_simp; ring)
      (by apply le_of_eq; unfold x y z w; push_cast; field_simp; ring)
      (by apply ge_of_eq; unfold x y z w; push_cast; field_simp; ring)
      (by apply le_of_eq; unfold x y z w; push_cast; field_simp; ring) using 1
    unfold x y z w
    field_simp
    ring
  · intro u hu
    have hs := lowerOne hu hk
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hs]

set_option maxHeartbeats 1600000 in
lemma twoCase (hb : 1/3 < b) {k : ℕ} (hk : 4 ≤ (k:ℝ))
    (hl : (k-1:ℝ)*(6*b-2) ≤ 24*C) (hr : 24*C ≤ (k:ℝ)*(6*b-2))
    (hg : 0 ≤ gap (6*b) (24*C) k) :
    wins b C (1/3+(2*k*(6*b-2:ℝ)-24*C)/(6*k*(k+1))) := by
  have kp : 0 < (k:ℝ) := by linarith
  have k1 : 0 < (k:ℝ)-1 := by linarith
  have k2 : 0 < (k:ℝ)-2 := by linarith
  have k3 : 0 < (k:ℝ)-3 := by linarith
  unfold gap at hg
  constructor
  · let x := ((2*k-2:ℝ)*(6*b-2)-24*C)/(2*(k-2)*(k-1))
    let y := (24*C-(2*k-3:ℝ)*(6*b)+k*(k-1))/(3*(k-3)*(k-2))
    let z := (k*(6*b-2:ℝ)-24*C)/(k*(k-3)*(k-2))
    let w := (24*C-(k-1:ℝ)*(6*b-2))/((k-2)*(k-1)*(k+1))
    have hx : 0 ≤ x := div_nonneg (by nlinarith only [hr,mul_nonneg k2.le (show 0 ≤ 6*b-2 by linarith)]) (by positivity)
    have hy' : 0 ≤ y := div_nonneg (by linarith only [hg]) (by positivity)
    have hz : 0 ≤ z := div_nonneg (by linarith only [hr]) (by positivity)
    have hw : 0 ≤ w := div_nonneg (by linarith only [hl]) (by positivity)
    convert put (b:=b) (C:=C) 2 3 k (k+1) (by decide) (by decide)
      (by exact_mod_cast kp) (by omega) x y z w hx hy' hz hw
      (by unfold x y z w; push_cast; field_simp; ring)
      (by apply le_of_eq; unfold x y z w; push_cast; field_simp; ring)
      (by apply ge_of_eq; unfold x y z w; push_cast; field_simp; ring)
      (by apply le_of_eq; unfold x y z w; push_cast; field_simp; ring) using 1
    unfold x y z w
    field_simp
    ring
  · intro u hu
    have hs := lowerTwo hu k
    rw [← le_sub_iff_add_le']
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hs]

lemma index {A X : ℝ} (hA : 0 < A) (hX : 0 ≤ X) :
    ∃ k : ℕ, ((k:ℝ)-1)*A ≤ X ∧ X < k*A := by
  refine ⟨⌊X/A⌋₊+1,?_,?_⟩
  · rw [Nat.cast_succ,add_sub_cancel_right]
    exact (le_div_iff₀ hA).mp (Nat.floor_le (div_nonneg hX hA.le))
  · rw [Nat.cast_succ]
    exact (div_lt_iff₀ hA).mp (Nat.lt_floor_add_one _)

lemma transfer {B X : ℝ} {j k : ℕ} (hj : 3 ≤ (j:ℝ))
    (hl : (j-3:ℝ)*B ≤ X) (hr : X ≤ (j-2:ℝ)*B)
    (hg : 0 < gap B X j) (hb : 2 < B)
    (hK : X < k*(B-2)) :
    4 ≤ (k:ℝ) ∧ 0 ≤ gap B X k := by
  unfold gap at hg ⊢
  have hbj : B < j := by
    by_contra! h
    nlinarith only [hg,hr,mul_nonneg (show 0 ≤ (j:ℝ)-1 by linarith) (sub_nonneg.mpr h)]
  have hjk : (j:ℝ)-1 ≤ (k:ℝ)-1 := by
    have hh : ((j:ℝ)-1)*(B-2) ≤ X := by
      rcases le_total B ((j:ℝ)-1) with hh|hh
      · linarith only [hl,hh]
      · nlinarith only [hg,mul_nonneg (show 0 ≤ (j:ℝ)-2 by linarith) (sub_nonneg.mpr hh)]
    have h' := lt_of_mul_lt_mul_right (hh.trans_lt hK) (sub_nonneg.mpr hb.le)
    have hjk : j ≤ k := by
      have hx : (j:ℝ) < k+1 := by linarith
      exact Nat.le_of_lt_succ (by exact_mod_cast hx)
    exact sub_le_sub (by exact_mod_cast hjk : (j:ℝ) ≤ k) le_rfl
  have hjk' : j ≤ k := by exact_mod_cast (show (j:ℝ) ≤ k by linarith)
  rcases eq_or_lt_of_le hjk' with rfl|hlt
  · refine ⟨?_,hg.le⟩
    have hh : 3 ≤ j := by exact_mod_cast hj
    by_cases he : j = 3
    · rw [he] at hg hK
      norm_num at hg hK
      linarith
    · exact_mod_cast (show 4 ≤ j by omega)
  · have h : (j:ℝ)+1 ≤ k := by exact_mod_cast hlt
    exact ⟨by linarith,by nlinarith only [hg,mul_nonneg (show 0 ≤ (k:ℝ)-j by linarith) (show 0 ≤ (k:ℝ)+j-1-2*B by linarith)]⟩

lemma both {b C v : ℝ} (hw : wins b C v) :
    sInf (S b C) = v ∧ sInf (S' b C) = v := by
  exact ⟨IsLeast.csInf_eq ⟨subset b C hw.1, fun u hu => hw.2 u hu⟩,
    IsLeast.csInf_eq ⟨hw.1,fun u hu => hw.2 u (subset b C hu)⟩⟩

lemma finite (hne : (S b C).Nonempty) : sInf (S b C) = sInf (S' b C) := by
  obtain ⟨v,hv⟩ := hne
  have hc := cnonneg hv
  suffices ∃ u, wins b C u by
    obtain ⟨u,hu⟩ := this
    exact (both hu).1.trans (both hu).2.symm
  rcases le_or_gt b (1/3) with h|h
  · exact ⟨_,basecase h hc⟩
  obtain ⟨r,hl,hr⟩ := index (show 0 < 6*b by linarith) (show 0 ≤ 24*C by positivity)
  let j := r+2
  have hj : 3 ≤ (j:ℝ) := by
    have hr' : 0 < (r:ℝ) := pos_of_mul_pos_left (by linarith : 0 < r*(6*b)) (by linarith)
    have hr'' : 0 < r := by exact_mod_cast hr'
    exact_mod_cast (show 3 ≤ r+2 by omega)
  have hjl : (j-3:ℝ)*(6*b) ≤ 24*C := by unfold j; push_cast; linarith only [hl]
  have hjr : 24*C ≤ (j-2:ℝ)*(6*b) := by unfold j; push_cast; linarith only [hr]
  rcases le_or_gt (gap (6*b) (24*C) j) 0 with hg|hg
  · exact ⟨_,oneCase hv hj hjl hjr hg⟩
  obtain ⟨k,hk,hk'⟩ := index (show 0 < 6*b-2 by linarith) (show 0 ≤ 24*C by positivity)
  have hh := transfer hj hjl hjr hg (by linarith) hk'
  exact ⟨_,twoCase h hh.1 hk hk'.le hh.2⟩

lemma asymptotic (hb : 1/3 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, ∀ C : ℝ, D ≤ C →
    (S b C).Nonempty ∧ |C*(sInf (S b C)-1/3) - (6*b-2)^2/144| < ε := by
  let A := 6*b-2
  have ha : 0 < A := by unfold A; linarith
  let M := max (12*b+4) (A^2/(144*ε))
  have hm : 0 < M := lt_of_lt_of_le (by linarith : 0 < 12*b+4) (le_max_left _ _)
  refine ⟨M*A/24,?_⟩
  intro C hc
  have hx : 0 ≤ 24*C := le_trans (mul_nonneg hm.le ha.le) (by linarith)
  obtain ⟨k,hl,hr⟩ := index ha hx
  have hk : M < k := lt_of_mul_lt_mul_right (by linarith only [hc,hr] : M*A < k*A) ha.le
  have hk1 : 12*b+4 < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : A^2/(144*ε) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hk0 : 0 < (k:ℝ) := hm.trans hk
  have hg : 0 ≤ gap (6*b) (24*C) k := by
    unfold gap
    nlinarith only [hx,hb,mul_nonneg hk0.le (show 0 ≤ (k:ℝ)-1-12*b by linarith)]
  have hw := twoCase hb (by linarith : 4 ≤ (k:ℝ)) hl hr.le hg
  refine ⟨⟨_,subset b C hw.1⟩,?_⟩
  rw [(both hw).1]
  have key : C*(1/3+(2*k*A-24*C)/(6*k*(k+1))-1/3)-A^2/144 =
      -(((k*A-24*C)^2+k*A^2)/(144*k*(k+1))) := by
    field_simp
    ring
  rw [key,abs_neg,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hs : (k*A-24*C)^2 ≤ A^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have he' := (div_lt_iff₀ (by positivity : 0 < 144*ε)).mp hk2
  linarith only [hs,mul_lt_mul_of_pos_right he' (by positivity : 0 < (k:ℝ)+1)]
end SupportFive

theorem Conjectures.TriangleLogSaving.Lm2 : (
open scoped Classical in
let law := fun (p : ℕ → ℝ) (m : ℝ) =>
 (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧ HasSum (fun i : ℕ => (i:ℝ)*p i) m
let F := fun (p : ℕ → ℝ) (k : ℕ) (x : ℝ) => HasSum (fun i => (i.choose k:ℝ)*p i) x
let S := fun b C : ℝ => {v : ℝ | ∃ p : ℕ → ℝ, law p 1 ∧ v = 1-p 0 ∧
 (∃ x ≤ (1:ℝ), F p 2 x) ∧ (∃ x ≥ b, F p 3 x) ∧ (∃ x ≤ C, F p 4 x)}
(∀ b C : ℝ, (S b C).Nonempty →
 sInf (S b C) = sInf {v : ℝ | ∃ p : ℕ → ℝ, law p 1 ∧ v = 1-p 0 ∧
 (∃ x ≤ (1:ℝ), F p 2 x) ∧ (∃ x ≥ b, F p 3 x) ∧ (∃ x ≤ C, F p 4 x) ∧
 ∃ T : Finset ℕ, T.card ≤ 5 ∧ ∀ i, i ∉ T → p i = 0}) ∧
∀ b : ℝ, 1/3 < b → ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ C : ℝ, D ≤ C →
 (S b C).Nonempty ∧ |C*(sInf (S b C)-1/3) - (6*b-2)^2/144| < ε
) := by
  intro law F S
  exact ⟨fun b C h => SupportFive.finite h,fun b hb ε he => SupportFive.asymptotic hb he⟩
end
