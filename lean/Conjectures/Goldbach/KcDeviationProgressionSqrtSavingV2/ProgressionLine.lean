import Mathlib

open Finset
open scoped Pointwise BigOperators
namespace ShortIntervalExceptions.ProgressionLine

abbrev Lat (r : ℕ) := Fin r → ℤ
def realPoint {r : ℕ} (p : Lat r) : Fin r → ℝ := fun k => (p k : ℝ)

structure Body (r : ℕ) where
  pts : Finset (Lat r)
  region : Set (Fin r → ℝ)
  convex : Convex ℝ region
  symm : ∀ x ∈ region, -x ∈ region
  lattice : ∀ x, x ∈ pts ↔ realPoint x ∈ region

def image {r : ℕ} (C : Body r) (φ : Lat r →+ ℤ) := C.pts.image φ

def line (x h : ℤ) (t : ℕ) := (range t).image (fun i : ℕ => x+(i:ℤ)*h)

lemma card_line (x : ℤ) {h : ℤ} (hh : h ≠ 0) (t : ℕ) : (line x h t).card = t := by
  rw [line,card_image_of_injective,card_range]
  intro i j hij
  exact_mod_cast mul_right_cancel₀ hh (add_left_cancel hij)

theorem line_in_body {r : ℕ} (C : Body r) (φ : Lat r →+ ℤ)
    (hQ : 2 ≤ (image C φ).card) :
    ∃ x h : ℤ, ∃ t : ℕ, h ≠ 0 ∧ 2 ≤ t ∧ line x h t ⊆ image C φ ∧
      (image C φ).card ≤ t^r := by
  classical
  let Q := image C φ
  have hr : 0 < r := by
    by_contra! hh
    obtain rfl : r = 0 := by omega
    have hc : C.pts.card ≤ 1 := Finset.card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _)
    have := (Finset.card_image_le (s:=C.pts) (f:=φ)).trans hc
    change 2 ≤ (C.pts.image φ).card at hQ
    omega
  have hex : ∃ t : ℕ, Q.card ≤ t^r := ⟨Q.card, Nat.le_pow hr⟩
  let t := Nat.find hex
  have ht : Q.card ≤ t^r := Nat.find_spec hex
  change 2 ≤ Q.card at hQ
  have ht2 : 2 ≤ t := by
    by_contra! hn
    have : t=0 ∨ t=1 := by omega
    rcases this with h|h
    · rw [h,zero_pow hr.ne'] at ht; omega
    · rw [h,one_pow] at ht; omega
  let l := t-1
  have hl : 0 < l := by dsimp [l]; omega
  have : NeZero l := ⟨hl.ne'⟩
  have hc : l^r < Q.card := by
    by_contra! hh
    have := Nat.find_min' hex hh
    change t ≤ l at this
    dsimp [l] at this
    omega
  have hrep (q : Q) : ∃ p ∈ C.pts, φ p = q.val := mem_image.mp q.property
  choose p hp hφ using hrep
  obtain ⟨q,q',hq,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun q : Q => fun k => ((p q k : ℤ) : ZMod l))
    (by simpa using hc)
  have hdiv k := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ l).mp (congrFun he k)
  choose d hd using hdiv
  have hvec : p q' = p q + (l:ℤ) • d := by
    ext k
    have h := hd k
    change _ = _ + (l:ℤ)*d k
    linarith
  have hdφ : φ d ≠ 0 := by
    intro hz
    have h := congrArg φ hvec
    rw [map_add,map_zsmul,hz,smul_zero,add_zero,hφ,hφ] at h
    exact hq (Subtype.ext h.symm)
  refine ⟨φ (p q),φ d,t,hdφ,ht2,?_,ht⟩
  rintro _ hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hil : i ≤ l := by have := mem_range.mp hi; dsimp [l]; omega
  let a := (i:ℝ)/(l:ℝ)
  have hlR : 0 < (l:ℝ) := by exact_mod_cast hl
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := (div_le_one hlR).mpr (by exact_mod_cast hil)
  have hs := C.convex ((C.lattice _).mp (hp q)) ((C.lattice _).mp (hp q'))
    (sub_nonneg.mpr ha1) ha (sub_add_cancel 1 a)
  refine mem_image.mpr ⟨p q+(i:ℤ) • d, (C.lattice _).mpr ?_, by rw [map_add,map_zsmul,zsmul_eq_mul]; simp⟩
  convert hs using 1
  ext k
  rw [hvec]
  simp [realPoint,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul,a]
  field_simp
  ring

/-- Midpoints of pairs of points of a symmetric convex body give the needed
quarter of a difference of two differences. -/
lemma quarter_mem {r} (C : Body r) {a b c d z : Lat r}
    (ha : a ∈ C.pts) (hb : b ∈ C.pts) (hc : c ∈ C.pts) (hd : d ∈ C.pts)
    (hz : (4:ℤ) • z = (a-b)-(c-d)) : z ∈ C.pts := by
  have hav (v w : Fin r → ℝ) (hv : v ∈ C.region) (hw : w ∈ C.region) :
      (1/2:ℝ) • v + (1/2:ℝ) • w ∈ C.region :=
    C.convex hv hw (by norm_num) (by norm_num) (by norm_num)
  have h1 := hav _ _ ((C.lattice _).mp ha) (C.symm _ ((C.lattice _).mp hb))
  have h2 := hav _ _ ((C.lattice _).mp hd) (C.symm _ ((C.lattice _).mp hc))
  apply (C.lattice _).mpr
  convert hav _ _ h1 h2 using 1
  ext k
  have he := congrFun hz k
  change 4*z k = a k-b k-(c k-d k) at he
  have he' : 4*(z k:ℝ) = (a k:ℝ)-b k-((c k:ℝ)-d k) := by exact_mod_cast he
  simp [realPoint,Pi.smul_apply]
  linarith

/-- Four residue classes per lattice dimension suffice even for a
many-to-one homomorphism φ. -/
theorem difference_bound {r} (C : Body r) (φ : Lat r →+ ℤ) :
    ((image C φ) - (image C φ)).card ≤ 4^r * (image C φ).card := by
  classical
  let Q := image C φ
  let D := Q-Q
  have hr (x : D) : ∃ a ∈ C.pts, ∃ b ∈ C.pts, φ a - φ b = x.val := by
    obtain ⟨y,hy,z,hz,he⟩ := Finset.mem_sub.mp x.property
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    exact ⟨a,ha,b,hb,he⟩
  choose a ha b hb he using hr
  let code (x : D) (k : Fin r) := ((a x k-b x k : ℤ) : ZMod 4)
  let cell (v : Fin r → ZMod 4) := univ.filter (fun x : D => code x=v)
  have hcell (v : Fin r → ZMod 4) : (cell v).card ≤ Q.card := by
    by_cases hn : (cell v).Nonempty
    · obtain ⟨o,ho⟩ := hn
      have hbnd (x : D) (hx : x ∈ cell v) : ∃ q ∈ Q, (4:ℤ)*q = x.val-o.val := by
        have hv := (mem_filter.mp ho).2.trans (mem_filter.mp hx).2.symm
        have hh (k) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp (congrFun hv k)
        choose z hz using hh
        have heq : (4:ℤ) • z = (a x-b x)-(a o-b o) := by
          ext k
          exact (hz k).symm
        refine ⟨φ z,mem_image.mpr ⟨z,quarter_mem C (ha x) (hb x) (ha o) (hb o) heq,rfl⟩,?_⟩
        have h := congrArg φ heq
        rw [map_zsmul] at h
        simpa only [zsmul_eq_mul,Int.cast_ofNat,map_sub,he] using h
      choose q hq hh using hbnd
      let f (x : D) := if hx : x ∈ cell v then q x hx else 0
      apply Finset.card_le_card_of_injOn f
      · intro x hx; change x ∈ cell v at hx; simpa [f,hx] using hq x hx
      · intro x hx y hy hxy
        change x ∈ cell v at hx
        change y ∈ cell v at hy
        simp only [f,dite_eq_left hx,dite_eq_left hy] at hxy
        apply Subtype.ext
        linarith [hh x hx,hh y hy,congrArg (fun z : ℤ => 4*z) hxy]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin r → ZMod 4))) (fun v _ => hcell v)
  change D.card ≤ _
  calc
    _ = (univ : Finset D).card := by simp
    _ = _ := Finset.card_eq_sum_card_fiberwise (f := code) (t := univ) (fun _ _ => mem_univ _)
    _ ≤ _ := by simpa [cell] using hsum

/-- A dense subset of a translate of a convex progression meets a *single*
ordinary progression with the stated count. No properness of φ is required. -/
theorem dense_line {r} (C : Body r) (φ : Lat r →+ ℤ) (B : Finset ℤ) (offset : ℤ)
    (hQ : 2 ≤ (image C φ).card) :
    ∃ x h : ℤ, ∃ t : ℕ, h ≠ 0 ∧ 2 ≤ t ∧ (image C φ).card ≤ t^r ∧
      t*(B.filter (fun b => b-offset ∈ image C φ)).card ≤
        (4^r*(image C φ).card) * (B ∩ line x h t).card := by
  classical
  let Q := image C φ
  let D := Q-Q
  let A := B.filter (fun b => b-offset ∈ Q)
  obtain ⟨x₀,h,t,hd,ht,hi,hpow⟩ := line_in_body C φ hQ
  let I := line x₀ h t
  have hcI : I.card = t := card_line x₀ hd t
  have hQne : Q.Nonempty := card_pos.mp (by change 2 ≤ Q.card at hQ; omega)
  obtain ⟨q,hq⟩ := hQne
  have hD : D.Nonempty := ⟨q-q, Finset.sub_mem_sub hq hq⟩
  let code (p : ℤ × ℤ) := p.1-offset-p.2
  let E := A ×ˢ I
  let fiber (z : ℤ) := E.filter (fun p => code p=z)
  have hmap : (E : Set _).MapsTo code D := by
    intro p hp
    exact Finset.sub_mem_sub (mem_filter.mp (mem_product.mp hp).1).2 (hi (mem_product.mp hp).2)
  obtain ⟨z,hz,hmax⟩ := exists_max_image D (fun z => (fiber z).card) hD
  have hsum : E.card ≤ D.card * (fiber z).card := calc
    _ = ∑ j ∈ D, (fiber j).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _j ∈ D, (fiber z).card := sum_le_sum hmax
    _ = _ := by simp
  have hcount : (fiber z).card ≤ (B ∩ line (offset+z+x₀) h t).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp,hz⟩ := mem_filter.mp hp
      obtain ⟨hpa,hpi⟩ := mem_product.mp hp
      obtain ⟨i,hi,he⟩ := mem_image.mp hpi
      refine mem_inter.mpr ⟨(mem_filter.mp hpa).1,mem_image.mpr ⟨i,hi,?_⟩⟩
      dsimp [code] at hz
      change x₀ + (i:ℤ)*h = p.2 at he
      linarith
    · intro p hp p' hp' he
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hp').2
      dsimp [code] at h1 h2
      apply Prod.ext he
      change p.1 = p'.1 at he
      linarith
  refine ⟨offset+z+x₀,h,t,hd,ht,hpow,?_⟩
  have he : E.card = t*A.card := by simp [E,hcI,Nat.mul_comm]
  rw [he] at hsum
  exact hsum.trans (Nat.mul_le_mul (difference_bound C φ) hcount)
end ShortIntervalExceptions.ProgressionLine
