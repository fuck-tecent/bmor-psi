import Conjectures.LonelyRunner.CoreForbiddenOverlap.Checks
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Edges

namespace CoreOverlap

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem seeds_verified : seedCheck = true := by
  decide +kernel

theorem bump_bound (n : ℕ) : bump n ≤ 100 := by
  have h : ∀ i : Fin 20, i.val*(20-i.val) ≤ 100 := by decide +kernel
  exact h ⟨n % 20,Nat.mod_lt _ (by decide)⟩

theorem seed_found {u v : ℕ} (hu : 0 < u) (huv : u < v)
    (hg : u.Coprime v) (h : both u v < 7/750) : (u,v) ∈ ratioSeeds := by
  have hv := hu.trans huv
  have h₁ := mul_lt_mul_of_pos_left h (by positivity : 0 < 400*(u:ℝ)*v)
  rw [both_basic hu hv hg] at h₁
  have h₂ : 15*basic u v < 56*u*v := by
    have h' : 15*(basic u v:ℝ) < 56*(u:ℝ)*v := by linarith only [h₁]
    exact_mod_cast h'
  have hmul : u*v < 375 := by
    have h₃ := bump_bound (u % 20 + 20 - v % 20)
    unfold basic at h₂
    rw [mul_assoc 4, mul_assoc 56] at h₂
    omega
  have hu' : u < 20 := by
    by_contra! he
    have h' := Nat.mul_le_mul he (he.trans huv.le)
    omega
  have hv' : v ≤ 375/u := (Nat.le_div_iff_mul_le hu).mpr (by rw [mul_comm]; omega)
  have h₃ := List.all_eq_true.mp seeds_verified u (memStep.mpr (by omega))
  have h₄ := List.all_eq_true.mp h₃ v (memStep.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h₄
  have := hg.gcd_eq_one
  rcases h₄ with ((h|h)|h)|h
  · omega
  · exact (h this).elim
  · omega
  · exact h

theorem reduced_edge {x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : both x y < 7/750) :
    ∃ p ∈ ratioSeeds, ∃ g : ℕ, 0 < g ∧ g*p.1 = x ∧ g*p.2 = y := by
  let g := Nat.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ex : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ey : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx' : 0 < x/g := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)) hg
  have hxy' : x/g < y/g := by
    apply lt_of_mul_lt_mul_left _ hg.le
    rwa [ex,ey]
  have eq := both_scale hg (x/g) (y/g)
  rw [ex,ey] at eq
  rw [eq] at h
  exact ⟨(x/g,y/g),seed_found hx' hxy' (Nat.coprime_div_gcd_div_gcd hg) h,g,hg,ex,ey⟩

theorem low_ratio {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (h : both x y < 7/750) :
    ∃ p ∈ oriented, ∃ g : ℕ, 0 < g ∧ g*p.1 = x ∧ g*p.2 = y := by
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · obtain ⟨p,hp,g,hg,ex,ey⟩ := reduced_edge hx hxy h
    exact ⟨p,List.mem_append_left _ hp,g,hg,ex,ey⟩
  · rw [both_comm] at h
    obtain ⟨p,hp,g,hg,ey,ex⟩ := reduced_edge hy hyx h
    exact ⟨p.swap,List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩),g,hg,ex,ey⟩

theorem edge_checked {p q : ℕ × ℕ} (hp : p ∈ oriented) (hq : q ∈ oriented)
    (hk : compatible p q = true) : edgeTest p q = true := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hp
  have hh : oriented.length = 200 := by decide +kernel
  have h := edgeChecked i (by omega)
  simp only [edgeRow,List.getElem?_eq_getElem hi,Option.getD_some,he] at h
  simpa only [hk,Bool.not_true,Bool.false_or] using List.all_eq_true.mp h q hq

theorem ratio_tight {p : ℕ × ℕ} {x y g : ℕ} (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    (ex : g*p.1 = x) (ey : g*p.2 = y) (h : both x y < 21/2500) : tightRatio p = true := by
  have h₁ : 0 < p.1 := by
    by_contra! hn
    rw [show p.1 = 0 by omega, mul_zero] at ex
    omega
  have h₂ : 0 < p.2 := by
    by_contra! hn
    rw [show p.2 = 0 by omega, mul_zero] at ey
    omega
  rw [← ex,← ey,both_scale hg] at h
  have hh := mul_lt_mul_of_pos_left h (by positivity : 0 < 400*(p.1:ℝ)*p.2)
  rw [both_scaled h₁ h₂] at hh
  have ht : 25*(scaled p.1 p.2:ℝ) < 84*(p.1:ℝ)*p.2 := by linarith only [hh]
  exact decide_eq_true (show 25*scaled p.1 p.2 < 84*p.1*p.2 by exact_mod_cast ht)

theorem scale_le_two {x y g : ℕ} {p : ℕ × ℕ} (hx : 0 < x)
    (ex : g*p.1 = x) (ey : g*p.2 = y) (h : Nat.gcd x y ≤ 2) : g ≤ 2 := by
  have hd : g ∣ Nat.gcd x y := Nat.dvd_gcd ⟨_,ex.symm⟩ ⟨_,ey.symm⟩
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) hd).trans h

theorem compatible_of_edges {p q : ℕ × ℕ} {g d x y z : ℕ} {t : ℝ}
    (hg : 0 < g) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (hyz : y < z)
    (ex : g*p.1 = x) (ey : g*p.2 = y) (ex' : d*q.1 = x) (ez : d*q.2 = z)
    (ht : (t = 7/750 ∧ Nat.gcd x y ≤ 2 ∧ Nat.gcd x z ≤ 2) ∨ t = 21/2500)
    (h₁ : both x y < t) (h₂ : both x z < t) : compatible p q = true := by
  have ho : p.2*q.1 < p.1*q.2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.mul_pos hg hd).le
    rw [show g*d*(p.2*q.1) = g*p.2*(d*q.1) by ring,ey,ex',
      show g*d*(p.1*q.2) = g*p.1*(d*q.2) by ring,ex,ez,mul_comm x z]
    exact Nat.mul_lt_mul_of_pos_right hyz hx
  simp only [compatible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨ho,?_⟩
  rcases ht with ⟨_,hg',hd'⟩|rfl
  · left
    have h₃ := scale_le_two hx ex ey hg'
    have h₄ := scale_le_two hx ex' ez hd'
    have he := ex.trans ex'.symm
    have h₅ : g = 1 ∨ g = 2 := by omega
    have h₆ : d = 1 ∨ d = 2 := by omega
    rcases h₅ with rfl|rfl <;> rcases h₆ with rfl|rfl <;> omega
  · exact Or.inr ⟨ratio_tight hg hx hy ex ey h₁,ratio_tight hd hx (hy.trans hyz) ex' ez h₂⟩

theorem primitive_scale {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    primitive (n*a) (n*b) (n*c) = primitive a b c := by
  unfold primitive
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
  simp only [Nat.mul_div_mul_left _ _ hn]

theorem primitive_one {a b c : ℕ} (hp : Nat.gcd (Nat.gcd a b) c = 1) :
    primitive a b c = (a,b,c) := by simp [primitive,hp]

theorem sorted_scale {n : ℕ} (hn : 0 < n) (x y z : ℕ) :
    sortedThree (n*x) (n*y) (n*z) =
      (n*(sortedThree x y z).1, n*(sortedThree x y z).2.1, n*(sortedThree x y z).2.2) := by
  simp only [sortedThree,Nat.mul_le_mul_left_iff hn]
  split_ifs <;> rfl

def unpackRaw (x y z : ℕ) : ℕ × ℕ × ℕ :=
  let t := sortedThree x y z
  primitive t.1 t.2.1 t.2.2

theorem unpack_scale {n : ℕ} (hn : 0 < n) (x y z : ℕ) :
    unpackRaw (n*x) (n*y) (n*z) = unpackRaw x y z := by
  simp only [unpackRaw, sorted_scale hn, primitive_scale hn]

theorem reconstruct {p q : ℕ × ℕ} {g d x y z : ℕ}
    (hg : 0 < g) (hd : 0 < d) (hx : 0 < x)
    (ex : g*p.1 = x) (ey : g*p.2 = y) (ex' : d*q.1 = x) (ez : d*q.2 = z) :
    unpack p q = unpackRaw x y z := by
  change unpackRaw (p.1*q.1) (p.2*q.1) (p.1*q.2) = unpackRaw x y z
  have h₁ : g*d*(p.1*q.1) = x*x := by
    rw [show g*d*(p.1*q.1) = g*p.1*(d*q.1) by ring, ex,ex']
  have h₂ : g*d*(p.2*q.1) = x*y := by
    rw [show g*d*(p.2*q.1) = d*q.1*(g*p.2) by ring,ex',ey]
  have h₃ : g*d*(p.1*q.2) = x*z := by
    rw [show g*d*(p.1*q.2) = g*p.1*(d*q.2) by ring,ex,ez]
  rw [← unpack_scale (Nat.mul_pos hg hd) (p.1*q.1) (p.2*q.1) (p.1*q.2),h₁,h₂,h₃,unpack_scale hx]

theorem two_low {a b c x y z : ℕ} {t : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : Nat.gcd (Nat.gcd a b) c = 1) (hn : pairwiseOne a b c ≠ true)
    (hx : 0 < x) (hy : 0 < y) (hyz : y < z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hs : sortedThree x y z = (a,b,c))
    (ht : (t = 7/750 ∧ Nat.gcd x y ≤ 2 ∧ Nat.gcd x z ≤ 2) ∨ t = 21/2500)
    (h₁ : both x y < t) (h₂ : both x z < t) : adequate a b c := by
  have hu : t ≤ 7/750 := by rcases ht with ⟨h,_,_⟩|h <;> linarith only [h]
  obtain ⟨p,hp',g,hg,ex,ey⟩ := low_ratio hx hy hxy (h₁.trans_le hu)
  obtain ⟨q,hq,d,hd,ex',ez⟩ := low_ratio hx (hy.trans hyz) hxz (h₂.trans_le hu)
  have he : unpack p q = (a,b,c) := by
    rw [reconstruct hg hd hx ex ey ex' ez]
    simp only [unpackRaw,hs,primitive_one hp]
  have h := edge_checked hp' hq (compatible_of_edges hg hd hx hy hyz ex ey ex' ez ht h₁ h₂)
  simp only [edgeTest,he,Bool.or_eq_true,decide_eq_true_eq] at h
  apply ok_sound (cop:=false) ha hab hbc hp (by simp)
  rcases h with ((h|h)|h)|h
  · omega
  · omega
  · exact (hn h).elim
  · exact h

end CoreOverlap
