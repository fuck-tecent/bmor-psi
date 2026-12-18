import Conjectures.Goldbach.FfsumOdd.WideSquare
import Conjectures.Goldbach.FfsumOdd.JetCells

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
For a linear functional on polynomials of degree below n, keep track of
both ends of a recurrence. The gap between its length and the degree
of its multiplier measures the constraints on the highest coefficients.
-/

variable {D H B F : Poly} {f g : Frequency} {n m k r s a : ℕ}

def shiftForm (f : Frequency) (D : Poly) : Frequency :=
  f.comp (LinearMap.mul 𝓚 Poly D)

@[simp] theorem shiftForm_apply (f : Frequency) (D X : Poly) :
    shiftForm f D X = f (D*X) := rfl

structure Relation (f : Frequency) (n r : ℕ) (D : Poly) : Prop where
  ne : D ≠ 0
  deg : D.natDegree ≤ r
  vanishes : ∀ t ∈ vectors (n-r), f (D*t) = 0

theorem exists_rel (f : Frequency) (n : ℕ) : ∃ r, ∃ D, Relation f n r D := by
  refine ⟨n,1,one_ne_zero,by simp,?_⟩
  intro t ht
  have h : t = 0 := by by_contra h; have := short_degree ht h; omega
  simp [h]

def width (f : Frequency) (n : ℕ) := Nat.find (exists_rel f n)

theorem rel_width (f : Frequency) (n : ℕ) : ∃ D, Relation f n (width f n) D :=
  Nat.find_spec (exists_rel f n)

theorem Relation.min (h : Relation f n r D) : width f n ≤ r :=
  Nat.find_min' (exists_rel f n) ⟨D,h⟩

theorem width_le (f : Frequency) (n : ℕ) : width f n ≤ n := by
  apply Relation.min (D := 1)
  refine ⟨one_ne_zero,by simp,?_⟩
  intro t ht
  have h : t = 0 := by by_contra h; have := short_degree ht h; omega
  simp [h]

theorem width_le_rank (f : Frequency) (he : m+k=n+1) (hm : r ≤ m) (hk : r ≤ k)
    (hr : r ≤ width f n) : r ≤ hRank f m k := by
  by_contra! hl
  have small {j t : ℕ} (h : hRank f j t < r) (hj : j ≤ t) (hx : r ≤ j)
      (he' : j+t=n+1) : False := by
    obtain ⟨D,hD,hd,ht⟩ := relation_of_rank le_rfl (h.trans_le hx) hj
    have hs : Relation f n (hRank f j t) D := ⟨hd,by have := short_degree hD hd; omega,by
      rw [show n-hRank f j t = t+j-(hRank f j t+1) by omega]
      exact ht⟩
    exact (h.trans_le (hr.trans hs.min)).false
  rcases le_total m k with h|h
  · exact small hl h hm he
  · exact small ((hRank_switch f k m).trans_lt hl) h hk (by omega)

theorem Relation.ker (h : Relation f n r D) (he : m+k=n+1)
    {t : Poly} (ht : t ∈ vectors (m-r)) (z : Window k) : f (D*t*z.val) = 0 := by
  rw [mul_assoc]
  apply h.vanishes
  by_cases hn : t = 0
  · simp [hn,mem_vectors]
  by_cases hz : z.val = 0
  · simp [hz,mem_vectors]
  rw [mem_vectors,degree_eq_natDegree (mul_ne_zero hn hz),natDegree_mul hn hz]
  exact_mod_cast (show t.natDegree+z.val.natDegree < n-r by
    have := short_degree ht hn
    have := short_degree (in_vectors z) hz
    omega)


theorem Relation.divide (h : Relation f n r D) (hr : r ≤ width f n)
    (he : m+k=n+1) (hm : r ≤ m) (hk : r ≤ k)
    (hF : F ∈ vectors m) (hf : ∀ t ∈ vectors k, f (F*t) = 0) :
    ∃ t ∈ vectors (m-r), F = D*t := by
  have hd : D.natDegree+(m-r) ≤ m := by have := h.deg; omega
  let L := timesPoly D hd
  have hl : LinearMap.range L ≤ LinearMap.ker (hankel f m k) := by
    rintro _ ⟨v,rfl⟩
    exact (hankel_ker _).mpr (h.ker he (in_vectors v))
  have heq : LinearMap.range L = LinearMap.ker (hankel f m k) := by
    apply Submodule.eq_of_le_of_finrank_le hl
    rw [LinearMap.finrank_range_of_inj (timesPoly_inj h.ne hd),window_finrank]
    have := rank_null f m k
    have := width_le_rank f he hm hk hr
    omega
  let v : Window m := ⟨F,mem_degreeLT.mpr (mem_vectors.mp hF)⟩
  have hv : v ∈ LinearMap.range L := by
    rw [heq]
    exact (hankel_ker v).mpr (fun t => hf _ (in_vectors t))
  obtain ⟨t,ht⟩ := hv
  exact ⟨t.val,in_vectors t,congrArg Subtype.val ht.symm⟩

theorem deriv_mem (h : F ∈ vectors n) : derivative F ∈ vectors n := by
  by_cases hf : F = 0
  · simp [hf,mem_vectors]
  rw [mem_vectors]
  exact (degree_derivative_lt hf).trans (mem_vectors.mp h)

theorem Relation.flat (h : Relation f n r D) (hr : r ≤ width f n)
    (hn : 2*r ≤ n) (hf : ∀ t, f (derivative t) = 0) :
    derivative D = 0 := by
  have hD : D ∈ vectors (r+1) := by
    rw [mem_vectors,degree_eq_natDegree h.ne]
    exact_mod_cast Nat.lt_succ_of_le h.deg
  have hv (t) (ht : t ∈ vectors (n-r)) : f (derivative D*t) = 0 := by
    simpa only [derivative_mul,map_add,h.vanishes _ (deriv_mem ht),add_zero] using hf (D*t)
  obtain ⟨y,_,hy⟩ := h.divide hr (by omega) (by omega) (by omega) (deriv_mem hD) hv
  by_contra he
  have hi := natDegree_le_of_dvd (show D ∣ derivative D from ⟨y,hy⟩) he
  have hj := degree_derivative_lt h.ne
  rw [degree_eq_natDegree he,degree_eq_natDegree h.ne] at hj
  exact hi.not_gt (by exact_mod_cast hj)

theorem Relation.trim (h : Relation f n r (D*H)) :
    Relation (shiftForm f D) (n-D.natDegree) (r-D.natDegree) H := by
  have hd := left_ne_zero_of_mul h.ne
  have hh := right_ne_zero_of_mul h.ne
  have hl := h.deg
  rw [natDegree_mul hd hh] at hl
  refine ⟨hh,by omega,?_⟩
  rw [show n-D.natDegree-(r-D.natDegree)=n-r by omega]
  intro t ht
  rw [shiftForm_apply,← mul_assoc]
  exact h.vanishes t ht

theorem Relation.grow (h : Relation (shiftForm f D) (n-D.natDegree) s H) (hd : D ≠ 0) :
    Relation f n (D.natDegree+s) (D*H) := by
  refine ⟨mul_ne_zero hd h.ne,by rw [natDegree_mul hd h.ne]; exact Nat.add_le_add_left h.deg _,?_⟩
  intro t ht
  rw [mul_assoc]
  apply h.vanishes
  rwa [Nat.sub_sub]

theorem width_trim (f : Frequency) (n : ℕ) (hd : D ≠ 0) :
    width f n ≤ D.natDegree+width (shiftForm f D) (n-D.natDegree) := by
  obtain ⟨_,h⟩ := rel_width (shiftForm f D) (n-D.natDegree)
  exact (h.grow hd).min


/-- Rectify the semilinearity before applying the polynomial rank lemmas. -/
def pullForm (f : Frequency) : Frequency where
  toFun t := frobeniusEquiv 𝓚 𝓹 (f (cartier t))
  map_add' t u := by rw [cartier_add,map_add,map_add]
  map_smul' c t := by
    obtain ⟨d,rfl⟩ := (frobeniusEquiv 𝓚 𝓹).surjective c
    have hc : (frobeniusEquiv 𝓚 𝓹) d • t = t * (C d)^𝓹 := by
      change d^𝓹 • t = _
      rw [smul_eq_C_mul,map_pow,mul_comm]
    rw [hc,cartier_mul_flat,mul_comm,← smul_eq_C_mul,map_smul,smul_eq_mul,map_mul]
    rfl

theorem pull_zero (f : Frequency) (t : Poly) :
    pullForm f t = 0 ↔ f (cartier t) = 0 :=
  map_eq_zero_iff _ (frobeniusEquiv 𝓚 𝓹).injective

theorem pull_flat (f : Frequency) (D t : Poly) :
    pullForm f (D^𝓹*t) = pullForm (shiftForm f D) t := by
  change frobeniusEquiv 𝓚 𝓹 (f (cartier _)) = frobeniusEquiv 𝓚 𝓹 (f (D*cartier t))
  rw [mul_comm,cartier_mul_flat,mul_comm]

theorem pull_rel (h : Relation f a r D) (hn : n/𝓹=a) :
    Relation (pullForm f) n (𝓹*r) (D^𝓹) := by
  refine ⟨pow_ne_zero _ h.ne,by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ h.deg,?_⟩
  intro t ht
  rw [pull_flat,pull_zero]
  apply h.vanishes
  by_cases he : cartier t = 0
  · simp [he,mem_vectors]
  have hv := cartier_degree he
  have ht' := short_degree ht (show t ≠ 0 by intro h; simp [h,cartier_zero] at he)
  have hl : (cartier t).natDegree + r < a := by
    rw [← hn,Nat.lt_div_iff_mul_lt char_pos,add_mul]
    rw [mul_comm r 𝓹]
    omega
  rw [mem_vectors,degree_eq_natDegree he]
  exact_mod_cast (show (cartier t).natDegree < a-r by omega)

theorem pull_width_le (f : Frequency) (hn : n/𝓹=a) :
    width (pullForm f) n ≤ 𝓹 * width f a := by
  obtain ⟨D,h⟩ := rel_width f a
  exact (pull_rel h hn).min

theorem pull_minimal (f : Frequency) (hn : 2 * width (pullForm f) n ≤ n) :
    ∃ D, Relation (pullForm f) n (width (pullForm f) n) (D^𝓹) := by
  obtain ⟨H,h⟩ := rel_width (pullForm f) n
  have he := h.flat le_rfl hn (fun t => (pull_zero _ _).mpr (by rw [cartier_derivative,map_zero]))
  exact ⟨flatRoot H,by rwa [root_contract he]⟩

theorem pull_width_ge (f : Frequency) (hn : n/𝓹=a) (hr : 2 * width (pullForm f) n ≤ n) :
    𝓹 * width f a ≤ width (pullForm f) n + 𝓹 := by
  obtain ⟨D,h⟩ := pull_minimal f hr
  let r := width (pullForm f) n
  have hh : Relation f a (r/𝓹+1) D := by
    refine ⟨by intro he; exact h.ne (by rw [he,zero_pow char_pos.ne']),?_,?_⟩
    · have := h.deg
      rw [natDegree_pow,mul_comm] at this
      exact Nat.le_succ_of_le ((Nat.le_div_iff_mul_le char_pos).mpr this)
    intro t ht
    by_cases hz : t = 0
    · simp [hz]
    let Z := X^(𝓹-1) * t^𝓹
    have hZ : Z ∈ vectors (n-r) := by
      have h₀ := short_degree ht hz
      have h₁ := Nat.mul_le_mul_left 𝓹 (show t.natDegree+1+(r/𝓹+1) ≤ a by omega)
      have h₂ : 𝓹*a ≤ n := hn ▸ Nat.mul_div_le n 𝓹
      have h₃ : r < 𝓹*(r/𝓹+1) := by
        exact Nat.lt_mul_div_succ r char_pos
      simp only [mul_add,mul_one] at h₁ h₃
      unfold Z
      rw [mem_vectors,degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hz)),
        natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hz),natDegree_X_pow,natDegree_pow]
      exact_mod_cast (show 𝓹-1+𝓹*t.natDegree < n-r by omega)
    have hh := h.vanishes Z hZ
    rw [pull_flat,pull_zero,shiftForm_apply] at hh
    simpa only [Z,cartier_mul_flat,cartier_X_pred,one_mul] using hh
  have hs := Nat.mul_le_mul_left 𝓹 hh.min
  rw [mul_add,mul_one] at hs
  exact hs.trans (Nat.add_le_add_right (Nat.mul_div_le r 𝓹) _)


/-- A nonzero frequency on the observation window can be detected even
if the perturbation is required to contain three copies of each factor. -/
theorem detect_cube (hp : 5 ≤ 𝓹) (h : Relation (pullForm f) (m+k) r (D^𝓹))
    (hr : r ≤ width (pullForm f) (m+k)) (hr₀ : 0 < r) (hm : r ≤ m)
    (hk : r ≤ k) (hF : monicAt m F) (hs : Squarefree F) :
    ∃ t ∈ vectors k, D^3 ∣ t ∧ f (cartier (F*t)) ≠ 0 := by
  have hD : D ≠ 0 := by intro he; exact h.ne (by rw [he,zero_pow char_pos.ne'])
  have he := h.deg
  rw [natDegree_pow] at he
  have hh : 3*D.natDegree ≤ r :=
    (Nat.mul_le_mul_right _ (by omega : 3 ≤ 𝓹)).trans he
  rw [show 𝓹 = 3+(𝓹-3) by omega,pow_add] at h
  have h₁ := h.trim
  have h₂ := hr.trans (width_trim _ _ (pow_ne_zero 3 hD))
  rw [natDegree_pow] at h₁ h₂
  by_contra! hl
  have h₃ : F ∈ vectors (m+1) := by
    rw [mem_vectors,degree_eq_natDegree hF.1.ne_zero,hF.2]
    exact_mod_cast Nat.lt_succ_self m
  have h₄ (t) (ht : t ∈ vectors (k-3*D.natDegree)) :
      shiftForm (pullForm f) (D^3) (F*t) = 0 := by
    rw [shiftForm_apply,pull_zero,mul_left_comm]
    apply hl _ _ (dvd_mul_right _ _)
    have hc := (vector_mul (pow_ne_zero 3 hD)).mpr ht
    rwa [natDegree_pow,Nat.add_sub_of_le (by omega)] at hc
  obtain ⟨t,ht,ht'⟩ := h₁.divide (by omega) (by omega) (by omega) (by omega) h₃ h₄
  have hu : IsUnit D := hs _ (by
    rw [← sq]
    exact (pow_dvd_pow D (by omega : 2 ≤ 𝓹-3)).trans (show D^(𝓹-3) ∣ F from ⟨t,ht'⟩))
  have hz := natDegree_eq_zero_iff_degree_le_zero.mpr (isUnit_iff_degree_eq_zero.mp hu).le
  have hne : t ≠ 0 := right_ne_zero_of_mul (ht' ▸ hF.1.ne_zero)
  have hd := hF.2
  rw [ht',natDegree_mul (pow_ne_zero _ hD) hne,natDegree_pow,hz,mul_zero] at hd
  have := short_degree ht hne
  omega

theorem pull_pos (hn : n/𝓹=a) (hf : ∃ t ∈ vectors a, f t ≠ 0) :
    0 < width (pullForm f) n := by
  obtain ⟨D,h⟩ := rel_width (pullForm f) n
  by_contra! hr
  have hd := Nat.eq_zero_of_le_zero (h.deg.trans hr)
  have hu : IsUnit D :=
    isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree h.ne,hd,Nat.cast_zero])
  obtain ⟨t,ht,ht'⟩ := hf
  have hn' : t ≠ 0 := by intro he; exact ht' (by rw [he,map_zero])
  let F : Poly := X^(𝓹-1)*t^𝓹
  have hF : F ∈ vectors n := by
    have hv := Nat.mul_le_mul_left 𝓹 (show t.natDegree+1 ≤ a from short_degree ht hn')
    have hm : 𝓹*a ≤ n := hn ▸ Nat.mul_div_le n 𝓹
    rw [mul_add,mul_one] at hv
    unfold F
    rw [mem_vectors,degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn')),
      natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hn'),natDegree_X_pow,natDegree_pow]
    exact_mod_cast (show 𝓹-1+𝓹*t.natDegree < n by have := char_pos; omega)
  obtain ⟨y,hy⟩ := (show D ∣ F from hu.dvd)
  have hh : y ∈ vectors (n-width (pullForm f) n) := by
    rw [Nat.eq_zero_of_le_zero hr,Nat.sub_zero,← vector_mul h.ne,hd,zero_add,← hy]
    exact hF
  have hc := (pull_zero _ _).mp (h.vanishes y hh)
  rw [← hy] at hc
  exact ht' (by simpa only [F,cartier_mul_flat,cartier_X_pred,one_mul] using hc)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The first recurrence belongs to the difference of the two lifted
frequencies. The second one acts after multiplication by the first
recurrence. Counting the successive kernels saves one full parameter.
-/

variable {M D E : Poly} {f g : Frequency} {a l m n r s : ℕ}

def liftForm (M : Poly) (f : Frequency) : Frequency :=
  f.comp (divByMonicHom M)

theorem lift_mul (hm : M.Monic) (f : Frequency) (t : Poly) :
    liftForm M f (M*t) = f t :=
  congrArg f (mul_divByMonic_cancel_left t hm)

def recur (f : Frequency) (n : ℕ) := (rel_width f n).choose

theorem recur_rel (f : Frequency) (n : ℕ) :
    Relation f n (width f n) (recur f n) := (rel_width f n).choose_spec

theorem Relation.drop (h : Relation (liftForm M f) a r D) (hm : M.Monic)
    (hl : M.natDegree+l ≤ a) : Relation f l r D := by
  refine ⟨h.ne,h.deg,?_⟩
  intro t ht
  by_cases hr : l ≤ r
  · have hz : t = 0 := by by_contra h'; have := short_degree ht h'; omega
    simp [hz]
  have h₀ := vectors_le ((vector_mul hm.ne_zero).mpr ht) (show M.natDegree+(l-r) ≤ a-r by omega)
  have hh := h.vanishes _ h₀
  rwa [mul_left_comm,lift_mul hm] at hh

theorem Relation.transfer (h : Relation (shiftForm f D) (n-r) s E) (hd : D ≠ 0)
    (hr : D.natDegree ≤ r) : Relation f n (r+s) (D*E) := by
  refine ⟨mul_ne_zero hd h.ne,by rw [natDegree_mul hd h.ne]; exact Nat.add_le_add hr h.deg,?_⟩
  intro t ht
  rw [mul_assoc]
  apply h.vanishes
  rwa [Nat.sub_sub]

theorem Relation.chain (h : Relation (f-g) n r D)
    (he : Relation (shiftForm g D) (n-r) s E) :
    Relation f n (r+s) (D*E) ∧ Relation g n (r+s) (D*E) := by
  have hu := he.transfer h.ne h.deg
  refine ⟨⟨hu.ne,hu.deg,?_⟩,hu⟩
  intro t ht
  by_cases hv : n ≤ r+s
  · have hz : t = 0 := by by_contra h'; have := short_degree ht h'; omega
    simp [hz]
  have h₀ := vectors_le ((vector_mul he.ne).mpr ht)
    (show E.natDegree+(n-(r+s)) ≤ n-r by have := he.deg; omega)
  have hh := h.vanishes _ h₀
  rwa [← mul_assoc,LinearMap.sub_apply,hu.vanishes t ht,sub_zero] at hh

abbrev Double := Frequency × Frequency

def pairSet (l : ℕ) : Finset Double := modes l ×ˢ modes l

def diffForm (M : Poly) (t : Double) : Frequency :=
  liftForm M (t.1-t.2)

def levelOne (M : Poly) (a : ℕ) (t : Double) := width (diffForm M t) a

def levelTwo (M : Poly) (a l : ℕ) (t : Double) :=
  width (shiftForm t.2 (recur (diffForm M t) a)) (l-levelOne M a t)

def firstSet (M : Poly) (a l r : ℕ) :=
  (pairSet l).filter (fun t => levelOne M a t = r)

def slice (M : Poly) (a l r s : ℕ) :=
  (firstSet M a l r).filter (fun t => levelTwo M a l t = s)

variable {t : Double}

theorem first_info (hm : M.Monic) (hl : M.natDegree+l ≤ a)
    (ht : t ∈ firstSet M a l r) :
    Relation (t.1-t.2) l r (recur (diffForm M t) a) := by
  rw [← (mem_filter.mp ht).2]
  exact (recur_rel (diffForm M t) a).drop hm hl

theorem slice_info (ht : t ∈ slice M a l r s) :
    ∃ E, Relation (shiftForm t.2 (recur (diffForm M t) a)) (l-r) s E := by
  rw [← (mem_filter.mp ht).2,← (mem_filter.mp (mem_filter.mp ht).1).2]
  exact rel_width _ _

theorem slice_small (hm : M.Monic) (hl : M.natDegree+l ≤ a)
    (ht : t ∈ slice M a l r s) :
    width t.1 l ≤ r+s ∧ width t.2 l ≤ r+s := by
  obtain ⟨_,hh⟩ := slice_info ht
  obtain ⟨h₁,h₂⟩ := (first_info hm hl (mem_filter.mp ht).1).chain hh
  exact ⟨h₁.min,h₂.min⟩

def restr (l : ℕ) (f : Frequency) : ShortDual l := f.comp (degreeLT 𝓚 l).subtype

theorem restr_uniq (hf : f ∈ modes l) (hg : g ∈ modes l) (h : restr l f = restr l g) : f = g := by
  by_contra he
  obtain ⟨x,hx,hh⟩ := modes_separate hf hg he
  exact hh (sub_eq_zero.mpr (congrArg (fun z : ShortDual l =>
    z ⟨x,mem_degreeLT.mpr (mem_vectors.mp hx)⟩) h))

theorem Relation.restr_kills (h : Relation f l r D) : restr l f ∈ kills l (l-r) D := by
  refine mem_filter.mpr ⟨mem_univ _,fun t ht => ?_⟩
  by_cases hr : l ≤ r
  · have hz : t = 0 := by by_contra h'; have := short_degree ht h'; omega
    simp [hz]
  have hv := vectors_le ((vector_mul h.ne).mpr ht)
    (show D.natDegree+(l-r) ≤ l by have := h.deg; omega)
  exact (extend_apply _ (⟨D*t,mem_degreeLT.mpr (mem_vectors.mp hv)⟩ : Window l)).trans
    (h.vanishes t ht)

theorem few_kills (hd : D ≠ 0) (hr : D.natDegree ≤ r) :
    (kills l (l-r) D).card ≤ 𝓺^r := by
  by_cases hl : r ≤ l
  · rw [count_kills hd (by omega)]
    exact Nat.pow_le_pow_right order_pos (by omega)
  have ht : Fintype.card (ShortDual l) = 𝓺^l := by
    rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := 𝓚),
      Subspace.dual_finrank_eq,window_finrank,Nat.card_eq_fintype_card,order_card]
  exact (card_le_univ _).trans (ht.le.trans (Nat.pow_le_pow_right order_pos (by omega)))

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Count a fibre of the bilinear form on two compatible first-order
congruence classes. Testing one dual basis vector at a time gives
a separate Hankel matrix on each Cartier coordinate.
-/

variable {B u v X Y Z : Poly} {m k e w h a r n : ℕ}
  {f : Frequency} {U V : Fin 𝓹 → Poly} {T : Finset Poly}

def reading (B X Y : Poly) : Poly := cartier (polar B * (X*Y)) /ₘ B

theorem reading_add (B X Y Z : Poly) : reading B X (Y+Z) = reading B X Y + reading B X Z := by
  rw [reading,reading,reading,mul_add,mul_add,cartier_add,add_divByMonic]

theorem reading_left (B X Y Z : Poly) : reading B (X+Z) Y = reading B X Y + reading B Z Y := by
  rw [reading,reading,reading,add_mul,mul_add,cartier_add,add_divByMonic]

theorem reading_flat (B X Y D : Poly) (hb : B.Monic) (hs : Squarefree B) (hd : dual B u v)
    (hx : jet B u X) (hy : jet B v Y) :
    reading B (X*D^𝓹) Y = D * reading B X Y := by
  obtain ⟨t,ht⟩ := dvd_cartier hs hd hx hy
  rw [reading,reading,show polar B*(X*D^𝓹*Y)=polar B*(X*Y)*D^𝓹 by ring,
    cartier_mul_flat,ht,mul_assoc,mul_divByMonic_cancel_left _ hb,mul_divByMonic_cancel_left _ hb,
    mul_comm]

theorem reading_step (hb : B.Monic) (X Y Z M : Poly) :
    reading B X (Y+B^2*M^𝓹*Z) = reading B X Y + M*cartier (X*Z) := by
  rw [reading_add]
  congr 1
  rw [reading,
    show polar B*(X*(B^2*M^𝓹*Z)) = (X*Z)*M^𝓹*(polar B*B^2) by ring,
    polar_square,cartier_mul_flat,cartier_mul_flat,mul_comm _ B,
    mul_divByMonic_cancel_left _ hb,mul_comm M]

theorem reading_probe (hb : B.Monic) (hp : paired B U V)
    (i) (t : Poly) (y : Vec k) :
    reading B (U i*t^𝓹) (synthBox V y) = (y i).val*t := by
  rw [reading,show polar B*(U i*t^𝓹*synthBox V y)=polar B*(U i*synth V (coords y))*t^𝓹 by
    unfold synthBox;ring,cartier_mul_flat,hp.observe,mul_assoc,mul_divByMonic_cancel_left _ hb]
  rfl

theorem probe_mem (hd : Matched B u v U V) (hv : Balanced B v e) (hw : 𝓹*m+e ≤ w)
    (i) (t : Window m) : U i*t.val^𝓹 ∈ jetBox B u (B.natDegree+w) := by
  refine mem_jetBox.mpr ⟨?_,(hd.left.congr i).mul_frob _⟩
  by_cases h : t.val = 0
  · simp [h,zero_pow char_pos.ne',mem_vectors]
  have hp := char_pos
  have hi := hv _ (hd.rightJet i) (hd.rightMonic i).ne_zero
  have he := hd.degrees i
  have ht : t.val.natDegree+1 ≤ m := short_degree (in_vectors t) h
  have hh := Nat.mul_le_mul_left 𝓹 ht
  rw [mul_add,mul_one] at hh
  rw [mem_vectors,degree_eq_natDegree (mul_ne_zero (hd.left.monic i).ne_zero (pow_ne_zero _ h)),
    natDegree_mul (hd.left.monic i).ne_zero (pow_ne_zero _ h),natDegree_pow]
  exact_mod_cast (show (U i).natDegree+𝓹*t.val.natDegree < B.natDegree+w by omega)

def nullSet (f : Frequency) (k m : ℕ) :=
  (univ : Finset (Window k)).filter fun y => hankel f k m y = 0

theorem nullSet_card (f : Frequency) (k m : ℕ) :
    (nullSet f k m).card = 𝓺^(k-hRank f k m) := by
  rw [nullSet,kernel_count (hankel f k m) _ (fun _ => Iff.rfl),window_finrank,hRank]

def nullVec (f : Frequency) (k m : ℕ) : Finset (Vec k) :=
  Fintype.piFinset fun _ : Fin 𝓹 => nullSet f k m

theorem nullVec_card (f : Frequency) (k m : ℕ) :
    (nullVec f k m).card = 𝓺^(𝓹*(k-hRank f k m)) := by
  rw [nullVec,Fintype.card_piFinset]
  simp only [nullSet_card,prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm _ 𝓹]

theorem reading_fiber (hb : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hv : Balanced B v e) (hw : 𝓹*m+e ≤ w) (hk : h+e < B.natDegree+𝓹*k)
    (ht : ∀ Y ∈ T, monicAt h Y ∧ jet B v Y)
    (hf : ∀ Y ∈ T, ∀ Z ∈ T, ∀ X ∈ jetBox B u (B.natDegree+w),
      f (reading B X Y) = f (reading B X Z)) :
    T.card ≤ 𝓺^(𝓹*(k-hRank f k m)) := by
  obtain ⟨U,V,hd,hp⟩ := dual_bases hb hs ha
  choose! y hy using fun Y hY => right_box hb hs ha hd hp hv (ht Y hY).1 (ht Y hY).2 hk
  by_cases hT : T.Nonempty
  · obtain ⟨Z,hZ⟩ := hT
    rw [← nullVec_card]
    apply card_le_card_of_injOn (fun Y => y Y - y Z)
    · intro Y hY
      apply Fintype.mem_piFinset.mpr
      intro i
      refine mem_filter.mpr ⟨mem_univ _,LinearMap.ext fun t => ?_⟩
      have hl := hf Y hY Z hZ _ (probe_mem hd hv hw i t)
      rw [← hy Y hY,← hy Z hZ,reading_probe hb hp,reading_probe hb hp] at hl
      change f (((y Y i).val-(y Z i).val)*t.val) = 0
      rw [sub_mul,map_sub,hl,sub_self]
    · exact fun _ h₁ _ h₂ he => box_inj hy h₁ h₂ (sub_left_inj.mp he)
  rw [not_nonempty_iff_eq_empty.mp hT,card_empty]
  exact Nat.zero_le _

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Duality for a multiplication test restricted to a linear space.
All identities are unnormalized, including the zero vector.
-/

variable {B u x y t : Poly} {n l m k : ℕ} {S T : Finset Poly}
  {f : Frequency}

structure Closed (S : Finset Poly) : Prop where
  add : ∀ {x y}, x ∈ S → y ∈ S → x+y ∈ S
  sub : ∀ {x y}, x ∈ S → y ∈ S → x-y ∈ S
  scale : ∀ {x}, x ∈ S → ∀ c : 𝓚, c • x ∈ S

theorem vectors_closed (n : ℕ) : Closed (vectors n) :=
  ⟨vector_add,vector_sub,vector_scale⟩

theorem jet_scale (h : jet B u x) (c : 𝓚) : jet B u (c • x) := by
  rw [smul_eq_C_mul,mul_comm]
  exact h.mul_flat derivative_C

theorem jet_closed (B u : Poly) (n : ℕ) : Closed (jetBox B u n) := by
  constructor
  · intro x y hx hy
    obtain ⟨h₁,h₂⟩ := mem_jetBox.mp hx
    obtain ⟨h₃,h₄⟩ := mem_jetBox.mp hy
    exact mem_jetBox.mpr ⟨vector_add h₁ h₃,h₂.add h₄⟩
  · intro x y hx hy
    obtain ⟨h₁,h₂⟩ := mem_jetBox.mp hx
    obtain ⟨h₃,h₄⟩ := mem_jetBox.mp hy
    exact mem_jetBox.mpr ⟨vector_sub h₁ h₃,h₂.sub h₄⟩
  · intro x hx c
    obtain ⟨h₁,h₂⟩ := mem_jetBox.mp hx
    exact mem_jetBox.mpr ⟨vector_scale h₁ c,jet_scale h₂ c⟩

theorem Closed.shift (hs : Closed S) (ht : t ∈ S) {R : Type*} [AddCommMonoid R]
    (F : Poly → R) : ∑ x ∈ S, F (x+t) = ∑ x ∈ S, F x :=
  sum_bij (fun x _ => x+t) (fun _ hx => hs.add hx ht)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun x hx => ⟨x-t,hs.sub hx ht,sub_add_cancel _ _⟩) (fun _ _ => rfl)

theorem Closed.phase_sum (hs : Closed S) (f : Frequency) :
    ∑ x ∈ S, phase f x = if ∀ x ∈ S, f x = 0 then (S.card:ℂ) else 0 := by
  split
  · rename_i h
    simpa using sum_congr (s₁ := S) (s₂ := S) rfl (fun x hx => phase_one f x (h x hx))
  · rename_i h
    push Not at h
    obtain ⟨x,hx,h₀⟩ := h
    obtain ⟨c,hc⟩ := phase_scale f h₀
    apply fixed_phase_zero hc
    rw [mul_sum]
    simpa only [phase_add,mul_comm] using hs.shift (hs.scale hx c) (phase f)

def radicalSet (S T : Finset Poly) (f : Frequency) :=
  S.filter (fun x => ∀ y ∈ T, f (x*y) = 0)

theorem rad_expand (S : Finset Poly) (ht : Closed T) (f : Frequency) :
    ∑ x ∈ S, ∑ y ∈ T, phase f (x*y) =
      ((radicalSet S T f).card:ℂ)*T.card := by
  rw [radicalSet,← nsmul_eq_mul,← sum_const,sum_filter]
  exact sum_congr rfl fun x _ => ht.phase_sum (shiftForm f x)

theorem rad_swap (hs : Closed S) (ht : Closed T) (f : Frequency) :
    (radicalSet S T f).card * T.card = (radicalSet T S f).card * S.card := by
  suffices h : ((radicalSet S T f).card:ℂ)*T.card =
      ((radicalSet T S f).card:ℂ)*S.card by exact_mod_cast h
  rw [← rad_expand _ ht,← rad_expand _ hs,sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [mul_comm]

theorem rad_vectors (f : Frequency) (m k : ℕ) :
    (radicalSet (vectors m) (vectors k) f).card = 𝓺^(m-hRank f m k) := by
  rw [← nullSet_card]
  symm
  refine card_bij (fun y _ => y.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro y hy
    refine mem_filter.mpr ⟨in_vectors y,?_⟩
    exact fun t ht => (hankel_ker y).mp (mem_filter.mp hy).2 ⟨t,mem_degreeLT.mpr (mem_vectors.mp ht)⟩
  · intro x hx
    obtain ⟨hv,hh⟩ := mem_filter.mp hx
    exact ⟨⟨x,mem_degreeLT.mpr (mem_vectors.mp hv)⟩,
      mem_filter.mpr ⟨mem_univ _,(hankel_ker _).mpr (fun t => hh _ (in_vectors t))⟩,rfl⟩

theorem pull_rank (f : Frequency) (he : m+k=n+1) (hl : n/𝓹=l) :
    min (min m k) (𝓹*width f l-𝓹) ≤ hRank (pullForm f) m k := by
  apply width_le_rank _ he (by omega) (by omega)
  by_cases hr : 2*width (pullForm f) n ≤ n
  · have := pull_width_ge f hl hr
    omega
  omega

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The loss from a common divisor is exactly offset by the frequency
of moduli divisible by it. The zero polynomial is counted separately.
-/

variable {S T : Finset Poly} {U : Poly → Finset Poly}
  {B D x u v : Poly} {n b H L e m k w l : ℕ} {f : Frequency}

def loss (B x : Poly) : ℕ := 𝓺^(GCDMonoid.gcd B x).natDegree

theorem multiples_cost (hd : D.Monic) (hs : S ⊆ monics b) (h : ∀ B ∈ S, D ∣ B) :
    S.card * 𝓺^D.natDegree ≤ 𝓺^b := by
  by_cases hl : D.natDegree ≤ b
  · have h₁ : S ⊆ (monics b).filter fun B => AdjoinRoot.mk D B = 0 :=
      fun B hB => mem_filter.mpr ⟨hs hB,AdjoinRoot.mk_eq_zero.mpr (h B hB)⟩
    refine (Nat.mul_le_mul_right _ (card_le_card h₁)).trans ?_
    rw [residue_count hd hl,← pow_add,Nat.sub_add_cancel hl]
  have hn : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hB
    obtain ⟨hb,hb'⟩ := mem_monics.mp (hs hB)
    exact hl ((natDegree_le_of_dvd (h B hB) hb.ne_zero).trans_eq hb')
  simp [hn]

theorem loss_sum (hx : x ≠ 0) (hs : S ⊆ monics b) (hd : (monicDivs x).card ≤ H) :
    ∑ B ∈ S, loss B x ≤ 𝓺^b * H := by
  let g (B : Poly) := GCDMonoid.gcd B x
  have hg (B) (_ : B ∈ S) : g B ∈ monicDivs x := by
    have hv : g B ∣ x := GCDMonoid.gcd_dvd_right _ _
    have hn : g B ≠ 0 := fun e => hx (zero_dvd_iff.mp (e ▸ hv))
    exact (mem_monicDivs hx).mpr ⟨(normalize_eq_self_iff_monic hn).mp (normalize_gcd B x),hv⟩
  rw [← sum_fiberwise_of_maps_to (g := g) hg]
  refine (sum_le_sum (g := fun _ => 𝓺^b) ?_).trans ?_
  · intro D hD
    let R := S.filter fun B => g B = D
    have ht (B) (hB : B ∈ R) : g B = D := (mem_filter.mp hB).2
    refine le_trans ?_ (multiples_cost ((mem_monicDivs hx).mp hD).1
      (show R ⊆ monics b from (filter_subset _ _).trans hs)
        (fun B hB => (ht B hB) ▸ (show g B ∣ B from GCDMonoid.gcd_dvd_left _ _)))
    rw [← smul_eq_mul,← sum_const]
    exact le_of_eq (sum_congr rfl fun B hB => congrArg (fun G : Poly => 𝓺^G.natDegree) (ht B hB))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ hd

theorem sum_jets (hs : S ⊆ monics b) (hu : ∀ B ∈ S, U B ⊆ vectors b)
    (ht : ∀ x ∈ T, x ≠ 0 → (monicDivs x).card ≤ H) :
    (∑ B ∈ S, ∑ u ∈ U B, (T.filter (jet B u)).card) ≤
      𝓺^(2*b)+T.card*(𝓺^b*H) := by
  have he : (∑ B ∈ S, ∑ u ∈ U B, (T.filter (jet B u)).card) =
      ∑ x ∈ T, ∑ B ∈ S, ((U B).filter fun u => jet B u x).card := by
    have count (s : Finset Poly) (p : Poly → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    simp only [count]
    rw [sum_comm (s := T)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  have h₀ (x : Poly) (hx : x ∈ T) :
      ∑ B ∈ S, ((U B).filter fun u => jet B u x).card ≤
        (if x = 0 then 𝓺^(2*b) else 0) + 𝓺^b*H := by
    by_cases h : x = 0
    · rw [ite_eq_left h]
      refine le_add_right (le_trans (sum_le_sum (g := fun _ => 𝓺^b) ?_) ?_)
      · exact fun B hB => (card_le_card ((filter_subset _ _).trans (hu B hB))).trans_eq (card_vectors b)
      rw [sum_const,smul_eq_mul,two_mul,pow_add]
      exact Nat.mul_le_mul_right _ ((card_le_card hs).trans_eq (card_monics b))
    rw [ite_eq_right h,zero_add]
    refine le_trans (sum_le_sum ?_) (loss_sum h hs (ht x hx h))
    intro B hB
    obtain ⟨hb,hb'⟩ := mem_monics.mp (hs hB)
    refine parameters_count hb.ne_zero rfl _ ?_
    intro u hu'
    have hv := mem_filter.mp hu'
    exact ⟨by rw [hb']; exact hu B hB hv.1,hv.2⟩
  refine (sum_le_sum h₀).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_const,smul_eq_mul]
  split <;> omega

def familyRad (B u : Poly) (m k : ℕ) (f : Frequency) :=
  (radicalSet (vectors k) (jetBox B u m) f).card

theorem average_rad (hs : S ⊆ monics b) (hu : ∀ B ∈ S, U B ⊆ vectors b)
    (hd : ∀ x ∈ vectors m, x ≠ 0 → (monicDivs x).card ≤ H)
    (hj : ∀ B ∈ S, ∀ u ∈ U B, (jetBox B u m).card = 𝓺^w) (f : Frequency) (k : ℕ) :
    (∑ B ∈ S, ∑ u ∈ U B, familyRad B u m k f)*𝓺^w ≤
      (𝓺^(2*b)+𝓺^(m-hRank f m k)*(𝓺^b*H))*𝓺^k := by
  let T := radicalSet (vectors m) (vectors k) f
  have h₀ (B u : Poly) : radicalSet (jetBox B u m) (vectors k) f = T.filter (jet B u) := by
    ext x
    simp only [radicalSet,T,mem_filter,mem_jetBox,and_assoc,and_left_comm,and_comm]
  have hh := sum_jets hs hu (T := T) (fun x hx => hd x (mem_filter.mp hx).1)
  have he : T.card = 𝓺^(m-hRank f m k) := rad_vectors f m k
  rw [he] at hh
  refine le_trans ?_ (Nat.mul_le_mul_right (𝓺^k) hh)
  simp only [sum_mul]
  refine sum_le_sum fun B hB => sum_le_sum fun u hu' => le_of_eq ?_
  rw [familyRad,← hj B hB u hu',rad_swap (vectors_closed k) (jet_closed ..),h₀,card_vectors]

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
At a short recurrence the kernel is a polynomial ideal with a degree
cutoff. Restricting to a first-order class costs at most one residue
modulo the common divisor.
-/

variable {B D u v x : Poly} {m n k w r e : ℕ} {f : Frequency}

theorem factor_jet_count (hb : B.Monic) (u D : Poly) (n : ℕ) :
    ((vectors n).filter (fun x => jet B u (D^𝓹*x))).card ≤
      loss B (D^𝓹) * (jetBox B u n).card := by
  let H := fun x => derivative x-u*x
  let g := fun x => H x % B
  let T := (vectors n).filter (fun x => jet B u (D^𝓹*x))
  let S := (vectors B.natDegree).filter (fun y => jet B y (D^𝓹))
  have hs : S.card ≤ loss B (D^𝓹) :=
    parameters_count hb.ne_zero rfl _ (fun _ hy => mem_filter.mp hy)
  have rem (x) : B ∣ H x-g x :=
    ⟨H x/B,by unfold g; linear_combination -(EuclideanDomain.mod_add_div (H x) B)⟩
  have hm (x) (hx : x ∈ T) : g x ∈ S := by
    have hd : B ∣ D^𝓹*H x := by
      have hj := (mem_filter.mp hx).2
      rw [jet,derivative_mul,derivative_flat,zero_mul,zero_add] at hj
      rwa [show D^𝓹*H x = D^𝓹*derivative x-u*(D^𝓹*x) by unfold H;ring]
    refine mem_filter.mpr ⟨mem_vectors.mpr ((degree_mod_lt _ hb.ne_zero).trans_le
      (degree_eq_natDegree hb.ne_zero).le),?_⟩
    rw [jet,derivative_flat,zero_sub,mul_comm]
    have hc := dvd_sub hd (dvd_mul_of_dvd_right (rem x) (D^𝓹))
    rw [← mul_sub,sub_sub_cancel] at hc
    exact dvd_neg.mpr hc
  have ht (y) (_ : y ∈ S) : (T.filter (fun x => g x = y)).card ≤ (jetBox B u n).card := by
    let R := T.filter (fun x => g x = y)
    by_cases hR : R.Nonempty
    · obtain ⟨z,hz⟩ := hR
      obtain ⟨hz₀,hz₁⟩ := mem_filter.mp hz
      apply card_le_card_of_injOn (fun x => x-z)
      · intro x hx
        obtain ⟨hx₀,hx₁⟩ := mem_filter.mp hx
        refine mem_jetBox.mpr ⟨vector_sub (mem_filter.mp hx₀).1 (mem_filter.mp hz₀).1,?_⟩
        have hd := dvd_sub (rem x) (rem z)
        rw [hx₁,hz₁,sub_sub_sub_cancel_right] at hd
        rw [jet,derivative_sub,mul_sub,sub_sub_sub_comm]
        exact hd
      · exact fun _ _ _ _ he => sub_left_inj.mp he
    exact (congrArg card (not_nonempty_iff_eq_empty.mp hR)).le.trans (Nat.zero_le _)
  have hcard : T.card = ∑ y ∈ S, (T.filter (fun x => g x = y)).card := by
    simpa [smul_eq_mul] using (sum_fiberwise_of_maps_to (g := g) hm (fun _ => (1:ℕ))).symm
  change T.card ≤ _
  rw [hcard]
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

theorem restricted_kernel (hb : B.Monic) (hs : Squarefree B) (ha : dual B u v)
    (hv : Balanced B v e)
    (h : Relation (pullForm f) (B.natDegree+w+k) r (D^𝓹))
    (hr : r ≤ width (pullForm f) (B.natDegree+w+k))
    (hz : r ≤ k) (hw : r+e ≤ w) :
    (radicalSet (jetBox B u (B.natDegree+w)) (vectors k) (pullForm f)).card ≤
      loss B (D^𝓹) * 𝓺^(w+1-r) := by
  let T := radicalSet (jetBox B u (B.natDegree+w)) (vectors k) (pullForm f)
  have h₀ (x) (hx : x ∈ T) : ∃ y ∈ vectors (B.natDegree+(w+1-r)), x = D^𝓹*y := by
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    have hh := vectors_le (mem_jetBox.mp hx).1 (Nat.le_succ _)
    rw [show B.natDegree+(w+1-r) = B.natDegree+w+1-r by omega]
    exact h.divide hr (by omega) (by omega) hz hh hf
  choose! g hg hg' using h₀
  rw [← jet_size hb hs ha.symm hv (show e ≤ w+1-r by omega)]
  refine le_trans ?_ (factor_jet_count hb u (D := D) _)
  apply card_le_card_of_injOn g
  · intro x hx
    exact mem_filter.mpr ⟨hg _ hx,by rw [← hg' _ hx]; exact (mem_jetBox.mp (mem_filter.mp hx).1).2⟩
  · exact fun x hx y hy he => by rw [hg' _ hx,hg' _ hy,he]

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

variable {M D E : Poly} {f g : Frequency} {a l m n r s : ℕ}

def relSet (r : ℕ) := (vectors (r+1)).erase (0 : Poly)

theorem mem_relSet : D ∈ relSet r ↔ D ≠ 0 ∧ D.natDegree ≤ r := by
  rw [relSet,mem_erase]
  refine and_congr_right fun hd => ?_
  rw [mem_vectors,degree_eq_natDegree hd]
  exact_mod_cast Nat.lt_succ_iff

theorem card_relSet (r : ℕ) : (relSet r).card ≤ 𝓺^(r+1) :=
  (card_le_card (erase_subset _ _)).trans_eq (card_vectors _)

def pairCode (l : ℕ) (t : Double) : ShortDual l × ShortDual l :=
  (restr l (t.1-t.2),restr l t.2)

theorem inj_pairCode {T : Finset Double} (hs : T ⊆ pairSet l) :
    Set.InjOn (pairCode l) T := by
  intro x hx y hy h
  have h₁ := mem_product.mp (hs hx)
  have h₂ := mem_product.mp (hs hy)
  have he := restr_uniq h₁.2 h₂.2 (congrArg Prod.snd h)
  refine Prod.ext (restr_uniq h₁.1 h₂.1 ?_) he
  have hl : restr l (x.1-x.2) = restr l (y.1-y.2) := congrArg Prod.fst h
  rw [he] at hl
  apply LinearMap.ext
  intro v
  exact sub_left_inj.mp (congrArg (fun z : ShortDual l => z v) hl)

theorem pair_card (l : ℕ) : (pairSet l).card = 𝓺^(2*l) := by
  rw [pairSet,card_product,card_modes,← pow_add,two_mul]

theorem first_bound (hm : M.Monic) (hl : M.natDegree+l ≤ a) :
    (firstSet M a l r).card ≤ 𝓺^(l+2*r+1) := by
  let T (D : Poly) := kills l (l-r) D ×ˢ (univ : Finset (ShortDual l))
  have hT (D) (hD : D ∈ relSet r) : (T D).card ≤ 𝓺^r * 𝓺^l := by
    obtain ⟨hd,hr⟩ := mem_relSet.mp hD
    unfold T
    rw [card_product,card_univ,← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := 𝓚),Subspace.dual_finrank_eq,window_finrank,
      Nat.card_eq_fintype_card,order_card]
    exact Nat.mul_le_mul_right _ (few_kills hd hr)
  refine (card_le_card_of_injOn (t := (relSet r).biUnion T) _
    ?_ (inj_pairCode (l := l) (filter_subset _ _))).trans ?_
  · intro t ht
    have hh := first_info hm hl ht
    exact mem_biUnion.mpr ⟨_,mem_relSet.mpr ⟨hh.ne,hh.deg⟩,
      mem_product.mpr ⟨hh.restr_kills,mem_univ _⟩⟩
  refine (card_biUnion_le_card_mul _ _ _ hT).trans ((Nat.mul_le_mul_right _ (card_relSet r)).trans ?_)
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

theorem slice_bound (hm : M.Monic) (hl : M.natDegree+l ≤ a) :
    (slice M a l r s).card ≤ 𝓺^(3*r+2*s+2) := by
  let T (z : Poly × Poly) := kills l (l-r) z.1 ×ˢ kills l (l-(r+s)) (z.1*z.2)
  let P := relSet r ×ˢ relSet s
  have hT (z) (hz : z ∈ P) : (T z).card ≤ 𝓺^r * 𝓺^(r+s) := by
    obtain ⟨hd,hr⟩ := mem_relSet.mp (mem_product.mp hz).1
    obtain ⟨he,hs⟩ := mem_relSet.mp (mem_product.mp hz).2
    unfold T
    rw [card_product]
    exact Nat.mul_le_mul (few_kills hd hr) (few_kills (mul_ne_zero hd he)
      (by rw [natDegree_mul hd he]; exact Nat.add_le_add hr hs))
  have hh : slice M a l r s ⊆ pairSet l := (filter_subset _ _).trans (filter_subset _ _)
  refine (card_le_card_of_injOn (t := P.biUnion T) _ ?_ (inj_pairCode hh)).trans ?_
  · intro t ht
    obtain ⟨E,he⟩ := slice_info ht
    have hd := first_info hm hl (mem_filter.mp ht).1
    exact mem_biUnion.mpr ⟨(_,E),mem_product.mpr ⟨mem_relSet.mpr ⟨hd.ne,hd.deg⟩,
      mem_relSet.mpr ⟨he.ne,he.deg⟩⟩,mem_product.mpr ⟨hd.restr_kills,
        (he.transfer hd.ne hd.deg).restr_kills⟩⟩
  refine (card_biUnion_le_card_mul _ _ _ hT).trans ?_
  unfold P
  rw [card_product]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (card_relSet _) (card_relSet _))).trans ?_
  rw [← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
A second moment before imposing the critical value. The two points in
one observation differ by a multiple of the square of the modulus.
-/

open scoped ComplexConjugate

variable {B M u v x y z : Poly} {m k a w h : ℕ} {f g : Frequency}
  {S T : Finset Poly} {W V : Poly → ℝ}

def jump (B M z : Poly) := B^2*M^𝓹*z

theorem jump_add (B M x y : Poly) : jump B M (x+y) = jump B M x + jump B M y := mul_add _ _ _

theorem jump_closed (B M : Poly) {z : Poly} (hz : z ∈ vectors k)
    (hk : B.natDegree+𝓹*M.natDegree+k ≤ h) :
    jump B M z ∈ jetBox B v (B.natDegree+h) := by
  have ht : (B^2*M^𝓹).natDegree + k ≤ B.natDegree+h := by
    have := natDegree_mul_le (p := B^2) (q := M^𝓹)
    rw [natDegree_pow,natDegree_pow] at this
    omega
  refine mem_jetBox.mpr ⟨?_,by rw [jump,mul_assoc]; exact jet_square_multiple _ _ _⟩
  by_cases h₀ : B^2*M^𝓹 = 0
  · simp [jump,h₀,mem_vectors]
  exact vectors_le ((vector_mul h₀).mpr hz) ht

theorem translate_jet (ht : z ∈ jetBox B u (B.natDegree+w))
    {R : Type*} [AddCommMonoid R] (F : Poly → R) :
    ∑ x ∈ monicJet B u w, F (x+z) = ∑ x ∈ monicJet B u w, F x := by
  have hv := mem_jetBox.mp ht
  have ha (x) (hx : x ∈ monicJet B u w) : x+z ∈ monicJet B u w := by
    obtain ⟨hm,hj⟩ := mem_monicJet.mp hx
    exact mem_monicJet.mpr ⟨monicAt_add hm (mem_vectors.mp hv.1),hj.add hv.2⟩
  refine sum_bij (fun x _ => x+z) ha (fun _ _ _ _ e => add_right_cancel e) ?_ (fun _ _ => rfl)
  intro x hx
  obtain ⟨hm,hj⟩ := mem_monicJet.mp hx
  refine ⟨x-z,mem_monicJet.mpr ⟨?_,hj.sub hv.2⟩,sub_add_cancel _ _⟩
  rw [sub_eq_add_neg]
  exact monicAt_add hm (by rw [degree_neg];exact mem_vectors.mp hv.1)

def stripe (B M : Poly) (k : ℕ) (F : Poly → ℂ) (y : Poly) :=
  ∑ z ∈ vectors k, F (y+jump B M z)

theorem stripe_shift (hz : z ∈ vectors k) (B M : Poly) (F : Poly → ℂ) (y : Poly) :
    stripe B M k F (y+jump B M z) = stripe B M k F y := by
  simpa only [stripe,jump_add,add_assoc,add_comm (jump B M z)] using
    sum_shift hz (fun x => F (y+jump B M x))

theorem stripe_mul (hk : B.natDegree+𝓹*M.natDegree+k ≤ h) (v : Poly)
    (F G : Poly → ℂ) :
    ∑ y ∈ monicJet B v h, stripe B M k F y * conj (stripe B M k G y) =
    (𝓺:ℂ)^k * ∑ y ∈ monicJet B v h, F y * conj (stripe B M k G y) := by
  let R := fun y => F y * conj (stripe B M k G y)
  have hc : (𝓺:ℂ)^k = ((vectors k).card:ℂ) := by rw [card_vectors,Nat.cast_pow]
  rw [hc,← nsmul_eq_mul,← sum_const]
  simp only [stripe,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hh := translate_jet (u := v) (jump_closed B M hz hk) R
  simp only [R,stripe_shift hz] at hh
  exact hh

def fieldTone (B M : Poly) (f : Frequency) (x y : Poly) :=
  phase (liftForm M f) (reading B x y)

def sampleTone (B M : Poly) (f : Frequency) (W : Poly → ℝ) (x y : Poly) :=
  (W y:ℂ)*fieldTone B M f x y

def part (B M : Poly) (k : ℕ) (f : Frequency) (W : Poly → ℝ) (x y : Poly) :=
  stripe B M k (sampleTone B M f W x) y

def cross (S T : Finset Poly) (B M : Poly) (k : ℕ) (f g : Frequency)
    (W V : Poly → ℝ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ T, part B M k f W x y * conj (part B M k g V x y)

def packet (S : Finset Poly) (B M : Poly) (f g : Frequency) (y z : Poly) :=
  ∑ x ∈ S, fieldTone B M f x y * conj (fieldTone B M g x (y+jump B M z))

set_option maxHeartbeats 650000 in
theorem cross_eq (hk : B.natDegree+𝓹*M.natDegree+k ≤ h)
    (S : Finset Poly) (v : Poly) (f g : Frequency) (W V : Poly → ℝ) :
    cross S (monicJet B v h) B M k f g W V =
      (𝓺:ℂ)^k * ∑ z ∈ vectors k, ∑ y ∈ monicJet B v h,
        (W y:ℂ)*V (y+jump B M z)*packet S B M f g y z := by
  unfold cross part
  simp_rw [stripe_mul hk]
  rw [← mul_sum]
  apply congrArg ((𝓺:ℂ)^k * ·)
  simp only [stripe,map_sum,mul_sum]
  rw [sum_comm (s := S)]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [packet,mul_sum]
  exact sum_congr rfl fun x _ => by rw [sampleTone,sampleTone,map_mul,Complex.conj_ofReal];ring

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

open scoped ComplexConjugate

variable {B M u v x y z : Poly} {m k a w h r e : ℕ} {f g : Frequency}
  {S T : Finset Poly} {W V : Poly → ℝ}

def testing (B M : Poly) (f g : Frequency) (y z x : Poly) :=
  liftForm M f (reading B x y) - liftForm M g (reading B x (y+jump B M z))

theorem testing_add (B M : Poly) (f g : Frequency) (y z x t : Poly) :
    testing B M f g y z (x+t) = testing B M f g y z x + testing B M f g y z t := by
  simp only [testing,reading_left,map_add]
  ring

theorem reading_scale (B x y : Poly) (c : 𝓚) :
    reading B ((c^𝓹) • x) y = c • reading B x y := by
  rw [reading,reading,smul_eq_C_mul,map_pow,
    show polar B*(C c ^ 𝓹*x*y) = polar B*(x*y)*C c ^ 𝓹 by ring,cartier_mul_flat,
    mul_comm _ (C c),← smul_eq_C_mul,smul_divByMonic]

theorem testing_scale (B M : Poly) (f g : Frequency) (y z x : Poly) (c : 𝓚) :
    testing B M f g y z (c^𝓹 • x) = c * testing B M f g y z x := by
  simp only [testing,reading_scale,map_smul,smul_eq_mul,mul_sub]

theorem packet_eq (S : Finset Poly) (B M : Poly) (f g : Frequency) (y z : Poly) :
    packet S B M f g y z = ∑ x ∈ S, additive (testing B M f g y z x) := by
  refine sum_congr rfl fun x _ => ?_
  rw [fieldTone,fieldTone,← phase_neg,testing,sub_eq_add_neg,AddChar.map_add_eq_mul,phase,phase,
    map_neg]

theorem packet_le (S : Finset Poly) (B M : Poly) (f g : Frequency) (y z : Poly) :
    ‖packet S B M f g y z‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj,fieldTone,phase_norm,mul_one,sum_const,nsmul_eq_mul,le_refl]

theorem packet_test (hp : packet (monicJet B u w) B M f g y z ≠ 0) :
    ∀ x ∈ jetBox B u (B.natDegree+w), testing B M f g y z x = 0 := by
  intro x hx
  by_contra ht
  obtain ⟨c,hc⟩ := additive_separates ht
  apply hp
  rw [packet_eq]
  apply fixed_phase_zero hc
  have h := translate_jet ((jet_closed ..).scale hx (c^𝓹))
    (fun X => additive (testing B M f g y z X))
  simp only [testing_add,testing_scale,AddChar.map_add_eq_mul,← sum_mul] at h
  rwa [mul_comm]

theorem testing_split (hb : B.Monic) (hm : M.Monic) (x y z : Poly) (f g : Frequency) :
    testing B M f g y z x =
      diffForm M (f,g) (reading B x y) - g (cartier (x*z)) := by
  rw [testing,jump,reading_step hb,map_add,lift_mul hm]
  change f _ - (g _ + g _) = (f-g) _ - _
  rw [LinearMap.sub_apply,sub_add_eq_sub_sub]

def liveYs (B M u v : Poly) (w h : ℕ) (f g : Frequency) (z : Poly) :=
  (monicJet B v h).filter fun y => packet (monicJet B u w) B M f g y z ≠ 0

theorem live_cost (hb : B.Monic) (hm : M.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hv : Balanced B v e) (hw : 𝓹*m+e ≤ w) (hk : h+e < 𝓹*k)
    (f g : Frequency) (z : Poly) :
    (liveYs B M u v w h f g z).card ≤ 𝓺^(𝓹*(k-hRank (diffForm M (f,g)) k m)) := by
  apply reading_fiber hb hs ha hv hw (by omega : B.natDegree+h+e < B.natDegree+𝓹*k)
    (fun _ hy => mem_monicJet.mp (mem_filter.mp hy).1)
  intro Y hY Z hZ X hX
  have h₁ := packet_test (mem_filter.mp hY).2 X hX
  have h₂ := packet_test (mem_filter.mp hZ).2 X hX
  rw [testing_split hb hm,sub_eq_zero] at h₁ h₂
  exact h₁.trans h₂.symm

end
end OddGoldbach.Critical.Wide

end

section

/-!
The wider degree range in odd characteristic, following Sihan Chen,
Critical polynomials and factorization patterns, §§13–14,
https://hexagonmath.org/2612.01695v1 (CC BY 4.0).
-/

open OddCarrier Polynomial Finset Module
open scoped Classical
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]
namespace OddGoldbach.Critical.Wide

noncomputable section

variable {B M D u v x y z : Poly} {m k a w h r e l : ℕ} {f g : Frequency}

theorem reading_mem (hb : B.Monic) (hs : Squarefree B)
    (ha : dual B u v) (hy : y ∈ monicJet B v h)
    (hx : x ∈ jetBox B u (B.natDegree+w))
    (he : w+h ≤ 𝓹*a) : reading B x y ∈ vectors a := by
  obtain ⟨hm,hY⟩ := mem_monicJet.mp hy
  obtain ⟨ht,hX⟩ := mem_jetBox.mp hx
  obtain ⟨t,hh⟩ := dvd_cartier hs ha hX hY
  rw [reading,hh,mul_divByMonic_cancel_left _ hb,mem_vectors]
  rw [mul_comm x y] at hh
  exact output_degree hb (mem_vectors.mp ht) (by rw [hm.2];omega) hh

theorem test_restrict (hb : B.Monic) (hm : M.Monic) (hs : Squarefree B)
    (ha : dual B u v) (he : w+h = 𝓹*a) (hr : 𝓹*r ≤ w)
    (hD : Relation (diffForm M (f,g)) a r D) (hy : y ∈ liveYs B M u v w h f g z)
    (hx : x ∈ jetBox B u (B.natDegree+(w-𝓹*r))) :
    pullForm (shiftForm g D) (z*x) = 0 := by
  obtain ⟨hy,hp⟩ := mem_filter.mp hy
  have h₁ := hD.deg
  have h₂ := Nat.mul_le_mul_left 𝓹 h₁
  have hv : x * D^𝓹 ∈ jetBox B u (B.natDegree+w) := by
    obtain ⟨ht,hj⟩ := mem_jetBox.mp hx
    refine mem_jetBox.mpr ⟨?_,hj.mul_frob D⟩
    rw [mul_comm]
    exact vectors_le ((vector_mul (pow_ne_zero 𝓹 hD.ne)).mpr ht) (by rw [natDegree_pow];omega)
  have ht := packet_test hp _ hv
  have hy' := reading_mem hb hs ha hy hx (a := a-r) (by rw [Nat.mul_sub];omega)
  rw [testing_split hb hm,reading_flat _ _ _ _ hb hs ha (mem_jetBox.mp hx).2
    (mem_monicJet.mp hy).2,hD.vanishes _ hy',zero_sub,neg_eq_zero,
    mul_right_comm,cartier_mul_flat,mul_comm _ D] at ht
  rw [pull_zero,shiftForm_apply,mul_comm z x]
  exact ht

theorem live_short (hb : B.Monic) (hm : M.Monic) (hs : Squarefree B)
    (ha : dual B u v) (he : w+h = 𝓹*a) (hr : 𝓹*r ≤ w)
    (hD : Relation (diffForm M (f,g)) a r D) (k : ℕ)
    (hz : z ∈ vectors k) (hy : (liveYs B M u v w h f g z).Nonempty) :
    z ∈ radicalSet (vectors k) (jetBox B u (B.natDegree+(w-𝓹*r))) (pullForm (shiftForm g D)) := by
  obtain ⟨y,hy⟩ := hy
  exact mem_filter.mpr ⟨hz,fun _ => test_restrict hb hm hs ha he hr hD hy⟩

theorem live_diagonal (hb : B.Monic) (hm : M.Monic)
    (hy : y ∈ liveYs B M u v w h f f z) (hz : z ∈ vectors k) :
    z ∈ radicalSet (vectors k) (jetBox B u (B.natDegree+w)) (pullForm f) := by
  refine mem_filter.mpr ⟨hz,?_⟩
  intro x hx
  have ht := packet_test (mem_filter.mp hy).2 x hx
  rw [testing_split hb hm,sub_eq_zero] at ht
  rw [pull_zero,mul_comm,← ht]
  simp [diffForm,liftForm]

end
end OddGoldbach.Critical.Wide

end
