import Mathlib
import Conjectures.TwinPrimes.FqtBezoutUnitsAndProgressionAvg
import Conjectures.TwinPrimes.FqtPelletDerivativeFiber

/-
The shift in the last assertion has unrestricted degree. Over the field of
three elements we can prescribe a separate prime divisor of the derivative
for every input, then vary the shift by cubes without changing derivatives.
We first leave a large family of squarefree inputs with distinct derivatives,
then keep a single sign. Pellet gives stability of the surviving signs.

The monic layers and divisor counts are from susuqqim (37ea8a2a).
The Pellet identity and resultant lemmas are from polarisl1n (ed756b4f).
-/

/- Choose a different high degree prime for each input. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

abbrev R := Polynomial (ZMod 3)
abbrev layer (n : ℕ) : Finset R := mon n
def pp (p : R) := p.Monic ∧ Irreducible p

lemma marker_coprime {p q : R} (hp : pp p) (hq : pp q) (h : p ≠ q) : IsCoprime p q := by
  apply hp.2.coprime_iff_not_dvd.mpr
  intro hd
  exact h (monic_eq_of_irreducible_dvd_pow hq.1 hq.2 hp.1 hp.2
    (a := 1) (by simpa using hd))

lemma crt (s : Finset R) (h : ∀ p ∈ s, pp p) (a : R → R) (k : ℕ) :
    ∃ y : R, ∀ p ∈ s, p^k ∣ y - a p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p s hn ih =>
    obtain ⟨y,hy⟩ := ih (fun q hq => h q (mem_insert_of_mem hq))
    let M := ∏ q ∈ s, q^k
    have hc : IsCoprime (p^k) M := by
      apply IsCoprime.prod_right
      intro q hq
      exact (marker_coprime (h p (mem_insert_self _ _)) (h q (mem_insert_of_mem hq))
        (by rintro rfl; contradiction)).pow
    obtain ⟨u,v,he⟩ := hc
    refine ⟨y + v*M*(a p-y),fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hq
    · refine ⟨u*(y-a q),?_⟩
      linear_combination (a q-y)*he
    · rw [add_sub_right_comm]
      exact dvd_add (hy q hq) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => t^k) hq) _) _)

def small (n : ℕ) : Finset R :=
  sel ((range (n+1)).biUnion layer) Irreducible

lemma mem_small {n : ℕ} {p : R} : p ∈ small n ↔ pp p ∧ p.natDegree ≤ n := by
  simp only [small,mem_sel,mem_biUnion,mem_range,layer,mem_mon_iff,pp]
  constructor
  · rintro ⟨⟨k,hk,hm,he⟩,hi⟩
    exact ⟨⟨hm,hi⟩,by omega⟩
  · rintro ⟨⟨hm,hi⟩,hn⟩
    exact ⟨⟨_,Nat.lt_succ_of_le hn,hm,rfl⟩,hi⟩

lemma big_prime (n : ℕ) : ∃ p : R, pp p ∧ n < p.natDegree := by
  let M := ∏ p ∈ small n, p
  have hm : M.Monic := monic_prod_of_monic _ _ fun _ hp => (mem_small.mp hp).1.1
  have hx : (X*M).Monic := monic_X.mul hm
  have hd : (1:R).natDegree < (X*M).natDegree := by
    rw [natDegree_one,natDegree_mul X_ne_zero hm.ne_zero,natDegree_X]
    omega
  obtain ⟨p,hp,hi,hdiv⟩ := exists_monic_irreducible_dvd (hx.add_of_left (degree_lt_degree hd))
    (by rw [natDegree_add_eq_left_of_natDegree_lt hd];rw [natDegree_one] at hd;exact hd)
  refine ⟨p,⟨hp,hi⟩,?_⟩
  by_contra! he
  have he' : p ∣ M := dvd_prod_of_mem _ (mem_small.mpr ⟨⟨hp,hi⟩,he⟩)
  exact hi.not_isUnit (isUnit_of_dvd_one ((dvd_add_right (dvd_mul_of_dvd_right he' X)).mp hdiv))

lemma markers (s : Finset R) (n : ℕ) :
    ∃ m : R → R, Set.InjOn m s ∧ ∀ f ∈ s, pp (m f) ∧ n < (m f).natDegree := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id,(fun _ _ _ _ e => e),by simp⟩
  | @insert f s hn ih =>
    obtain ⟨m,hm,hg⟩ := ih
    obtain ⟨p,hp,hbig⟩ := big_prime (max n (s.sup fun i => (m i).natDegree))
    have hne (i) (hi : i ∈ s) : p ≠ m i := by
      intro e
      have ht := le_sup (f := fun i => (m i).natDegree) hi
      rw [e] at hbig
      exact (not_le_of_gt hbig) (ht.trans (le_max_right _ _))
    let w := fun i => if i = f then p else m i
    have hw (i) (hi : i ∈ s) : w i = m i := ite_eq_right (by rintro rfl;contradiction)
    have he : w f = p := ite_eq_left rfl
    refine ⟨w,?_,?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|hi1 <;> rcases mem_insert.mp hj with rfl|hj1
      · rfl
      · exact (hne _ hj1 (he.symm.trans (hij.trans (hw _ hj1)))).elim
      · exact (hne _ hi1 (he.symm.trans (hij.symm.trans (hw _ hi1)))).elim
      · exact hm hi1 hj1 ((hw _ hi1).symm.trans (hij.trans (hw _ hj1)))
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · rw [he]
        exact ⟨hp,(le_max_left _ _).trans_lt hbig⟩
      · rw [hw _ hi]
        exact hg _ hi

end
end UnboundedShift

/- Fix the derivative and its congruences before choosing any signs. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

def tag (n : ℕ) (m : R → R) := Function.invFunOn m (layer n : Set R)

structure Frame (n : ℕ) where
  m : R → R
  A : R
  inj : Set.InjOn m (layer n)
  prime : ∀ f ∈ layer n, pp (m f) ∧ n < (m f).natDegree
  atTag : ∀ f ∈ layer n, m f ^ 2 ∣ A + f
  atSmall : ∀ p ∈ small n, p ^ 2 ∣ A

lemma frame (n : ℕ) : Nonempty (Frame n) := by
  obtain ⟨m,hi,hp⟩ := markers (layer n) n
  let S := (layer n).image m
  let r : R → R := fun p => if p ∈ S then -tag n m p else 0
  have hg : ∀ p ∈ small n ∪ S, pp p := by
    intro p h
    rcases mem_union.mp h with h|h
    · exact (mem_small.mp h).1
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
      exact (hp f hf).1
  obtain ⟨A,ha⟩ := crt _ hg r 2
  refine ⟨⟨m,A,hi,hp,?_,?_⟩⟩
  · intro f hf
    have ht : m f ∈ S := mem_image_of_mem m hf
    have he : tag n m (m f) = f := hi.leftInvOn_invFunOn hf
    simpa only [r,ht,↓reduceIte,he,sub_neg_eq_add] using ha (m f) (mem_union_right _ ht)
  · intro p h
    have ht : p ∉ S := by
      intro he
      obtain ⟨f,hf,rfl⟩ := mem_image.mp he
      exact (not_le_of_gt (hp f hf).2) (mem_small.mp h).2
    simpa only [r,ht,↓reduceIte,sub_zero] using ha p (mem_union_left _ h)

lemma deriv_dvd {p f : R} (h : p^2 ∣ f) : p ∣ derivative f := by
  obtain ⟨g,rfl⟩ := h
  rw [derivative_mul,derivative_pow]
  refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _) _)
    (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _)
  simp

lemma large_eq {p a b : R} {n : ℕ} (hp : n < p.natDegree)
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) (hd : p ∣ a-b) : a = b := by
  by_contra he
  exact (not_le_of_gt hp) ((natDegree_le_of_dvd hd (sub_ne_zero.mpr he)).trans
    ((natDegree_sub_le _ _).trans (max_le ha hb)))

variable {n : ℕ} (c : Frame n)
def Frame.D (f : R) := derivative (c.A + f)

lemma Frame.same {f g : R} (hf : f ∈ layer n) (hg : g ∈ layer n)
    (h : c.m g ∣ c.D f) : derivative f = derivative g := by
  have he := dvd_sub h (deriv_dvd (c.atTag g hg))
  unfold Frame.D at he
  rw [map_add,map_add,add_sub_add_left_eq_sub] at he
  apply large_eq (c.prime g hg).2 _ _ he
  · exact (natDegree_derivative_le _).trans (by rw [(mem_mon_iff.mp hf).2];omega)
  · exact (natDegree_derivative_le _).trans (by rw [(mem_mon_iff.mp hg).2];omega)

lemma Frame.nz (hn : 2 ≤ n) {f : R} (hf : f ∈ layer n) : c.D f ≠ 0 := by
  intro he
  have hx : (X^n:R) ∈ layer n := mem_mon_iff.mpr ⟨monic_X_pow _,(natDegree_X_pow _)⟩
  have hl : (X:R).natDegree < (X^n:R).natDegree := by rw [natDegree_X,natDegree_X_pow];omega
  have hy : (X^n+X:R) ∈ layer n := mem_mon_iff.mpr
    ⟨(monic_X_pow _).add_of_left (degree_lt_degree hl),
      (natDegree_add_eq_left_of_natDegree_lt hl).trans (natDegree_X_pow _)⟩
  have h := (c.same hf hx (by rw [he];exact dvd_zero _)).symm.trans
    (c.same hf hy (by rw [he];exact dvd_zero _))
  rw [map_add,derivative_X] at h
  exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero _).symm))

def Frame.ps := (layer n).biUnion fun f => primes (c.D f)

lemma Frame.has (hn : 2 ≤ n) {p : R} (hp : p ∈ c.ps) : pp p := by
  obtain ⟨f,hf,hd⟩ := mem_biUnion.mp hp
  exact ⟨((mem_primes_iff (c.nz hn hf)).mp hd).1,((mem_primes_iff (c.nz hn hf)).mp hd).2.1⟩

def Frame.res (S : Finset R) (p : R) :=
  if ∃ g ∈ layer n, c.m g = p ∧ g ∉ S then -tag n c.m p else 0

lemma Frame.res_tag (S : Finset R) {g : R} (hg : g ∈ layer n) (h : g ∉ S) :
    c.res S (c.m g) = -g := by
  have he : tag n c.m (c.m g) = g := c.inj.leftInvOn_invFunOn hg
  unfold Frame.res
  rw [ite_eq_left (by exact ⟨g,hg,rfl,h⟩),he]

lemma deriv_cube (g : R) : derivative (g^3) = 0 := by
  rw [derivative_pow]
  have he : ((3:ℕ) : ZMod 3) = 0 := by decide
  rw [he,map_zero,zero_mul,zero_mul]

end
end UnboundedShift

/- Adjust the residues by cubes while keeping the same degree for all choices. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

variable {n : ℕ} (c : Frame n)
def Frame.shift (S : Finset R) (L : ℕ) (h : R) :=
  (∀ f ∈ layer n, (f + h).Monic ∧ (f + h).natDegree = L ∧ derivative (f + h) = c.D f) ∧
  ∀ p ∈ c.ps, p ∣ h - c.res S p

lemma Frame.shifts (hn : 2 ≤ n) : ∃ L : ℕ, ∀ S : Finset R, ∃ h, c.shift S L h := by
  let M := ∏ p ∈ c.ps, p
  have hm : M.Monic := monic_prod_of_monic _ _ fun _ hp => (c.has hn hp).1
  let k := c.A.natDegree + n + 1
  let W := M * X^k
  have hw : W.Monic := hm.mul (monic_X_pow k)
  have hw' : W.natDegree = M.natDegree + k := by
    unfold W
    rw [natDegree_mul hm.ne_zero (monic_X_pow k).ne_zero, natDegree_X_pow]
  refine ⟨3 * W.natDegree,fun S => ?_⟩
  have hroot (p : R) (hp : p ∈ c.ps) : ∃ b : R, p ∣ b^3 - (c.res S p - c.A) := by
    have hi := c.has hn hp
    obtain ⟨b,hb⟩ := FqtPellet.lift_root (t := c.res S p - c.A)
      hi.1 hi.2 (show ¬p ∣ (1:R) from fun he => hi.2.not_isUnit (isUnit_of_dvd_one he))
    exact ⟨b,by simpa only [ZMod.ringChar_zmod_n,one_mul] using hb⟩
  choose! b hb using hroot
  obtain ⟨u,hu⟩ := crt c.ps (fun _ hp => c.has hn hp) b 1
  let B := W + u % M
  have hlt : (u % M).natDegree < W.natDegree := by
    have hle : (u % M).natDegree ≤ M.natDegree := natDegree_le_of_degree_le ((mem_low_iff_degree_lt.mp (mod_mem_low hm u)).le)
    rw [hw']
    unfold k
    omega
  have hmB : B.Monic := hw.add_of_left (degree_lt_degree hlt)
  have hd : (B^3).natDegree = 3 * W.natDegree := by
    rw [natDegree_pow,show B.natDegree = W.natDegree from natDegree_add_eq_left_of_natDegree_lt hlt]
  refine ⟨c.A + B^3,?_,?_⟩
  · intro f hf
    have hlt' : (f+c.A).natDegree < (B^3).natDegree := by
      apply (natDegree_add_le _ _).trans_lt
      rw [hd, hw',(mem_mon_iff.mp hf).2]
      unfold k
      omega
    rw [← add_assoc,add_comm (f+c.A),add_comm f c.A]
    rw [add_comm f c.A] at hlt'
    refine ⟨(hmB.pow 3).add_of_left (degree_lt_degree hlt'),
      (natDegree_add_eq_left_of_natDegree_lt hlt').trans hd,?_⟩
    rw [map_add,deriv_cube,zero_add]
    rfl
  · intro p hp
    have hpm : p ∣ M := dvd_prod_of_mem _ hp
    have hdv : p ∣ B - b p := by
      have h1 : p ∣ u - u % M := hpm.trans ((dvd_sub_iff_mod_eq hm (mod_mem_low hm u)).mpr rfl)
      have h2 : p ∣ u - b p := by simpa only [pow_one] using hu p hp
      rw [show B - b p = W + ((u-b p)-(u - u % M)) by unfold B;ring]
      exact dvd_add (dvd_mul_of_dvd_left hpm _) (dvd_sub h2 h1)
    rw [show c.A + B^3 - c.res S p =
      (B^3-b p^3)+(b p^3-(c.res S p-c.A)) by ring]
    exact dvd_add (hdv.trans (sub_dvd_pow_sub_pow _ _ 3)) (hb p hp)

end
end UnboundedShift

/- Count squarefree inputs and bound the size of each derivative fiber. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

def clean (n : ℕ) := (layer n).filter Squarefree

lemma geo_bound (n k : ℕ) (hk : k ≤ n) :
    2 * (∑ j ∈ range k, 3^(n-(j+1))) + (3:ℕ)^(n-k) = 3^n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have ht : 3^(n-k) = (3:ℕ)^(n-(k+1))*3 := by
      convert pow_succ 3 (n-(k+1)) using 2
      omega
    have := ih (by omega)
    omega

lemma clean_many (n : ℕ) : 3^n ≤ 2*(clean n).card := by
  let bad := (layer n).filter fun f => ¬ Squarefree f
  let B (p : R) := sel (layer n) (fun f => p^2 ∣ f)
  have hs : bad ⊆ (range (n/2)).biUnion (fun j => (layer (j+1)).biUnion B) := by
    intro f hf
    obtain ⟨hf,hb⟩ := mem_filter.mp hf
    obtain ⟨hm,hd⟩ := mem_mon_iff.mp hf
    rw [squarefree_iff_no_irreducibles hm.ne_zero] at hb
    push Not at hb
    obtain ⟨p,hi,hp⟩ := hb
    let q := normalize p
    have hqm : q.Monic := monic_normalize hi.ne_zero
    have hqi : Irreducible q := (irreducible_normalize_iff).mpr hi
    have hdv : q^2 ∣ f := (pow_dvd_pow_of_dvd (normalize_associated p).dvd 2).trans
      (by rw [sq];exact hp)
    have hk := natDegree_le_of_dvd hdv hm.ne_zero
    rw [natDegree_pow,hd] at hk
    have hq := irreducible_natDegree_pos hqi
    exact mem_biUnion.mpr ⟨q.natDegree-1,mem_range.mpr (by omega),
      mem_biUnion.mpr ⟨q,mem_mon_iff.mpr ⟨hqm,by omega⟩,mem_sel.mpr ⟨hf,hdv⟩⟩⟩
  have hbd : bad.card ≤ ∑ j ∈ range (n/2), 3^(n-(j+1)) := by
    refine (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum ?_))
    intro j hj
    have hk : 2*(j+1) ≤ n := by rw [mem_range] at hj;omega
    refine card_biUnion_le.trans ?_
    have he (p) (hp : p ∈ layer (j+1)) : (B p).card = 3^(n-2*(j+1)) := by
      obtain ⟨hm,hd⟩ := mem_mon_iff.mp hp
      unfold B layer
      rw [card_mon_multiples hk (mem_mon_iff.mpr ⟨hm.pow 2,by rw [natDegree_pow,hd]⟩),
        ZMod.card]
    rw [sum_congr rfl he,sum_const,smul_eq_mul,layer,card_mon,ZMod.card,← pow_add]
    exact le_of_eq (congrArg (fun z => 3^z) (by omega))
  have he : (clean n).card + bad.card = 3^n := by
    rw [show (3:ℕ)^n = (layer n).card by rw [layer,card_mon,ZMod.card]]
    exact card_filter_add_card_filter_not Squarefree
  have := geo_bound n (n/2) (by omega)
  have hp := Nat.zero_le ((3:ℕ)^(n-n/2))
  omega

lemma residue_inj (r : ℕ) {f g : R} (hf : f ∈ layer (3*r)) (hg : g ∈ layer (3*r))
    (hd : derivative f = derivative g)
    (he : (fun i : Fin r => f.coeff (3*i.val)) = (fun i => g.coeff (3*i.val))) :
    f = g := by
  ext j
  by_cases hlt : j < 3*r
  · by_cases h3 : 3 ∣ j
    · obtain ⟨k,rfl⟩ := h3
      exact congrFun he ⟨k,by omega⟩
    · cases j with
      | zero => simp at h3
      | succ j =>
        have hne : ((j : ZMod 3) + 1) ≠ 0 := by
          rw [← Nat.cast_succ,Ne,ZMod.natCast_eq_zero_iff]
          exact h3
        have h := congrArg (fun p : R => p.coeff j) hd
        simp only [coeff_derivative] at h
        exact mul_right_cancel₀ hne h
  · obtain ⟨hm,hd⟩ := mem_mon_iff.mp hf
    obtain ⟨hm',hd'⟩ := mem_mon_iff.mp hg
    rcases eq_or_lt_of_le (not_lt.mp hlt) with hj|h
    · subst j
      exact (hd ▸ hm.coeff_natDegree : f.coeff (3*r) = 1).trans
        (hd' ▸ hm'.coeff_natDegree : g.coeff (3*r) = 1).symm
    · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),
          coeff_eq_zero_of_natDegree_lt (hd'.trans_lt h)]

lemma many (r : ℕ) :
    ∃ S : Finset R, S ⊆ clean (3*r) ∧ Set.InjOn (derivative (R := ZMod 3)) (S : Set R) ∧ 3^(2*r) ≤ 2*S.card := by
  let U := clean (3*r)
  let V := U.image (fun f => derivative f)
  let t := Function.invFunOn (derivative (R := ZMod 3)) (U : Set R)
  have ht (b) (hb : b ∈ V) : t b ∈ U ∧ derivative (t b) = b := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    exact ⟨Function.invFunOn_apply_mem (f := derivative) hf,Function.invFunOn_apply_eq hf⟩
  refine ⟨V.image t,?_,?_,?_⟩
  · intro f hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hf
    exact (ht b hb).1
  · intro f hf g hg he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    rw [(ht a ha).2,(ht b hb).2] at he
    rw [he]
  · have hc : U.card ≤ 3^r * V.card := by
      refine card_le_mul_card_image_of_maps_to (fun f hf => mem_image_of_mem (fun z : R => derivative z) hf)
        _ (fun b _ => ?_)
      have hcard : (univ : Finset (Fin r → ZMod 3)).card = 3^r := by simp [ZMod.card]
      rw [← hcard]
      apply card_le_card_of_injOn (fun (f : R) (i : Fin r) => f.coeff (3*i.val)) (fun _ _ => mem_univ _)
      intro f hf g hg he
      obtain ⟨hf,ef⟩ := mem_filter.mp hf
      obtain ⟨hg,eg⟩ := mem_filter.mp hg
      exact residue_inj r (mem_filter.mp hf).1 (mem_filter.mp hg).1 (ef.trans eg.symm) he
    have hc' : 3^(3*r) ≤ 2*U.card := clean_many _
    have eq : (V.image t).card = V.card := by
      apply card_image_of_injOn
      exact fun a ha b hb he => (ht a ha).2.symm.trans
        ((congrArg derivative he).trans (ht b hb).2)
    rw [eq]
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℕ) < 3^r)
    rw [← pow_add,show r+2*r=3*r by omega]
    exact hc'.trans ((Nat.mul_le_mul_left 2 hc).trans_eq (by ring))

end
end UnboundedShift

/- The selected inputs survive and the other inputs have a repeated factor. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

variable {n L : ℕ} {c : Frame n} {h f : R} {S : Finset R}

lemma killed (hn : 2 ≤ n) (hw : c.shift S L h) (hf : f ∈ layer n) (hnot : f ∉ S) :
    FqtPellet.mu (f+h) = 0 := by
  have hp := (c.prime f hf).1
  have hd : c.m f ∣ c.D f := deriv_dvd (c.atTag f hf)
  have hm : c.m f ∈ c.ps := by
    apply mem_biUnion.mpr
    refine ⟨f,hf,?_⟩
    exact (mem_primes_iff (c.nz hn hf)).mpr ⟨hp.1,hp.2,hd⟩
  have ha := hw.2 _ hm
  rw [c.res_tag S hf hnot,sub_neg_eq_add,add_comm] at ha
  have he : ¬ Squarefree (f+h) := by
    intro hs
    have hc := (separable_def _).mp (PerfectField.separable_iff_squarefree.mpr hs)
    rw [(hw.1 _ hf).2.2] at hc
    exact hp.2.not_isUnit (hc.isUnit_of_dvd' ha hd)
  simp only [FqtPellet.mu,he,↓reduceIte]

lemma alive (hn : 2 ≤ n) (hw : c.shift S L h) (hf : f ∈ layer n)
    (hs : f ∈ S) (hsq : Squarefree f) : Squarefree (f+h) := by
  rw [squarefree_iff_no_irreducibles (hw.1 _ hf).1.ne_zero]
  intro q hq hd
  let p := normalize q
  have hp : pp p := ⟨monic_normalize hq.ne_zero,irreducible_normalize_iff.mpr hq⟩
  have hp2 : p^2 ∣ f+h := (pow_dvd_pow_of_dvd (normalize_associated q).dvd 2).trans
    (by rw [sq];exact hd)
  have hpd := deriv_dvd hp2
  rw [(hw.1 _ hf).2.2] at hpd
  have hpf : p ∣ f+h := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
  have hin : p ∈ c.ps := mem_biUnion.mpr
    ⟨f,hf,(mem_primes_iff (c.nz hn hf)).mpr ⟨hp.1,hp.2,hpd⟩⟩
  have hh := hw.2 _ hin
  by_cases ht : ∃ g ∈ layer n, c.m g = p ∧ g ∉ S
  · obtain ⟨g,hg,hpg,hg'⟩ := ht
    rw [← hpg] at hh hpf
    rw [c.res_tag S hg hg',sub_neg_eq_add,add_comm] at hh
    have he := dvd_sub hpf hh
    rw [add_sub_add_right_eq_sub] at he
    have eq := large_eq (c.prime g hg).2 (mem_mon_iff.mp hf).2.le (mem_mon_iff.mp hg).2.le he
    exact hg' (eq ▸ hs)
  · rw [Frame.res,ite_eq_right ht,sub_zero] at hh
    have hdiv : p ∣ f := (dvd_add_left hh).mp hpf
    have hdle := (natDegree_le_of_dvd hdiv (mem_mon_iff.mp hf).1.ne_zero).trans
      (mem_mon_iff.mp hf).2.le
    have ha := deriv_dvd (c.atSmall p (mem_small.mpr ⟨hp,hdle⟩))
    unfold Frame.D at hpd
    rw [map_add] at hpd
    have hc := (separable_def _).mp (PerfectField.separable_iff_squarefree.mpr hsq)
    exact hp.2.not_isUnit (hc.isUnit_of_dvd' hdiv ((dvd_add_right ha).mp hpd))

end
end UnboundedShift

/- Deleting whole derivative classes preserves the discriminants of all survivors. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

variable {n L : ℕ} {c : Frame n} {h f : R} {S : Finset R}

lemma stable {T : Finset R} {h' : R} (hn : 2 ≤ n)
    (hw : c.shift S L h) (hw' : c.shift T L h')
    (ht : T ⊆ S) (hi : Set.InjOn (derivative (R := ZMod 3)) (S : Set R))
    (hs : S ⊆ layer n) (hf : f ∈ T) :
    FqtPellet.mu (f+h') = FqtPellet.mu (f+h) := by
  have hfl := hs (ht hf)
  obtain ⟨hm,hd,he⟩ := hw.1 _ hfl
  obtain ⟨hm',hd',he'⟩ := hw'.1 _ hfl
  have hodd : Odd (Fintype.card (ZMod 3)) := by rw [ZMod.card];decide
  have hres : (c.D f).resultant (f+h') = (c.D f).resultant (f+h) := by
    rw [FqtPellet.res_primes (c.nz hn hfl),FqtPellet.res_primes (c.nz hn hfl),hd,hd']
    congr 1
    apply prod_congr rfl
    intro p hp
    obtain ⟨hpm,_,hdiv⟩ := (mem_primes_iff (c.nz hn hfl)).mp hp
    have hp' : p ∈ c.ps := mem_biUnion.mpr ⟨f,hfl,hp⟩
    have hr : c.res T p = c.res S p := by
      have iff' : (∃ g ∈ layer n, c.m g = p ∧ g ∉ T) ↔ (∃ g ∈ layer n, c.m g = p ∧ g ∉ S) := by
        constructor
        · rintro ⟨g,hg,rfl,hgt⟩
          refine ⟨g,hg,rfl,fun hgs => hgt ?_⟩
          have eq : f = g := hi (ht hf) hgs (c.same hfl hg hdiv)
          exact eq ▸ hf
        · rintro ⟨g,hg,hp1,hgs⟩
          exact ⟨g,hg,hp1,fun e => hgs (ht e)⟩
      simp only [Frame.res,iff']
    have hsub := dvd_sub (hw'.2 _ hp') (hw.2 _ hp')
    rw [hr,sub_sub_sub_cancel_right] at hsub
    have eq := FqtPellet.res_congr (g := f+h') (h := f+h) hpm
      (by rw [add_sub_add_left_eq_sub];exact hsub)
    rw [hd,hd'] at eq
    rw [eq]
  rw [FqtPellet.pellet hodd _ hm',FqtPellet.pellet hodd _ hm,
    FqtPellet.discr_res hm',FqtPellet.discr_res hm,he,he',
    resultant_comm (f+h') (c.D f),resultant_comm (f+h) (c.D f)]
  rw [hres,hd,hd']

def mob (f : R) : ℝ :=
  if ¬f.Monic then 0 else if ¬Squarefree f then 0
  else if (UniqueFactorizationMonoid.normalizedFactors f).card % 2 = 0 then 1 else -1

lemma mob_eq {f : R} (hm : f.Monic) :
    mob f = (FqtPellet.mu f : ℝ) := by
  classical
  by_cases hs : Squarefree f
  · have equal : primes f = (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
      ext p
      rw [mem_primes_iff hm.ne_zero,Multiset.mem_toFinset,
        UniqueFactorizationMonoid.mem_normalizedFactors_iff' hm.ne_zero]
      constructor
      · rintro ⟨hp,hi,hv⟩
        exact ⟨hi,hp.normalize_eq_self,hv⟩
      · rintro ⟨hi,hn,hv⟩
        exact ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp hn,hi,hv⟩
    have ec := congrArg Finset.card equal
    rw [Multiset.toFinset_card_of_nodup
      ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs)] at ec
    simp only [mob,FqtPellet.mu,hm,hs,not_true_eq_false,↓reduceIte,ec,Int.cast_pow,Int.cast_neg,
      Int.cast_one]
    split
    · rename_i h
      rw [(even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero h)).neg_one_pow]
    · rename_i h
      rw [(Nat.odd_iff.mpr (show _ % 2 = 1 by omega)).neg_one_pow]
  · simp [mob,FqtPellet.mu,hs]

lemma signs (S : Finset R) (m : R → ℤ) (h : ∀ f ∈ S, m f = 1 ∨ m f = -1) :
    ∃ T : Finset R, T ⊆ S ∧ S.card ≤ 2*T.card ∧
      ∃ b : ℤ, (b = 1 ∨ b = -1) ∧ ∀ f ∈ T, m f = b := by
  have he := card_filter_add_card_filter_not (s := S) (fun f => m f = 1)
  by_cases hb : S.card ≤ 2*(S.filter fun f => m f = 1).card
  · exact ⟨_,filter_subset _ _,hb,1,Or.inl rfl,fun _ hf => (mem_filter.mp hf).2⟩
  · refine ⟨S.filter (fun f => ¬ m f = 1),filter_subset _ _,by omega,-1,Or.inr rfl,?_⟩
    intro f hf
    obtain ⟨hs,hn⟩ := mem_filter.mp hf
    exact (h f hs).resolve_left hn

end
end UnboundedShift

/- At degree 12k we can achieve at least a quarter of 3 to the power 8k. -/
namespace UnboundedShift
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
noncomputable section

theorem lower (k : ℕ) (hk : 1 ≤ k) :
    ∃ h : R, (3:ℝ)^(8*k) ≤ 4 * |∑ f ∈ layer (12*k), mob (f+h)| := by
  let n := 12*k
  have hn : 2 ≤ n := by unfold n;omega
  obtain ⟨c⟩ := frame n
  obtain ⟨L,hL⟩ := c.shifts hn
  have hm := many (4*k)
  rw [show 3*(4*k)=n by unfold n;omega,show 2*(4*k)=8*k by omega] at hm
  obtain ⟨S,hS,hi,hcard⟩ := hm
  have hs : S ⊆ layer n := fun _ hf => (mem_filter.mp (hS hf)).1
  obtain ⟨a,ha⟩ := hL S
  have hsg (f) (hf : f ∈ S) : FqtPellet.mu (f+a) = 1 ∨ FqtPellet.mu (f+a) = -1 := by
    have hsq := alive hn ha (hs hf) hf (mem_filter.mp (hS hf)).2
    simp only [FqtPellet.mu,hsq,↓reduceIte]
    rcases Nat.even_or_odd (primes (f+a)).card with h|h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  obtain ⟨T,ht,hb,b,hb',he⟩ := signs S (fun f => FqtPellet.mu (f+a)) hsg
  obtain ⟨h,hw⟩ := hL T
  have heq : ∑ f ∈ layer n, mob (f+h) = (T.card:ℝ)*(b:ℝ) := by
    rw [← sum_subset (ht.trans hs) (fun f hf hnot => by
      rw [mob_eq (hw.1 _ hf).1,killed hn hw hf hnot,Int.cast_zero])]
    have he' (f) (hf : f ∈ T) : mob (f+h) = (b:ℝ) := by
      rw [mob_eq (hw.1 _ (hs (ht hf))).1,stable hn ha hw ht hi hs hf,he f hf]
    rw [sum_congr rfl he',sum_const,nsmul_eq_mul]
  have hu : |(b:ℝ)| = 1 := by rcases hb' with rfl|rfl <;> norm_num
  refine ⟨h,?_⟩
  change (3:ℝ)^(8*k) ≤ 4 * |∑ f ∈ layer n, mob (f+h)|
  rw [heq,abs_mul,hu,mul_one,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show 3^(8*k) ≤ 4*T.card by omega)

lemma impossible (C : ℝ) (n₀ : ℕ) (hb : ∀ n : ℕ, n₀ ≤ n → 1 ≤ n → ∀ h : R,
    |∑ f ∈ layer n, mob (f+h)| ≤ C * (3:ℝ)^((n:ℝ)/2 + 1/12*(n:ℝ))) : False := by
  obtain ⟨k,hk,hgt⟩ := ((Filter.eventually_ge_atTop (n₀+1)).and
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).eventually
      (Filter.eventually_gt_atTop (4*C)))).exists
  obtain ⟨h,hh⟩ := lower k (by omega)
  have hu := hb (12*k) (by omega) (by omega) h
  have he : (((12*k:ℕ):ℝ)/2 + 1/12*((12*k:ℕ):ℝ)) = ((7*k:ℕ):ℝ) := by push_cast;ring
  rw [he,Real.rpow_natCast] at hu
  rw [show 8*k= k+7*k by omega,pow_add] at hh
  have ha := mul_lt_mul_of_pos_right hgt (by positivity : (0:ℝ) < 3^(7*k))
  linarith only [ha,hu,hh]

end
end UnboundedShift

/- Specialize both moduli to one and impose no extra leading coefficients. -/
theorem Conjectures.Cuts.Refute8e5a85c9e58c1e8c063661a5 : ¬ (by
  classical
  exact (
  let monicOf : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let polyVec : ∀ (K : Type) [Field K] (d : ℕ), (Fin d → K) → Polynomial K :=
    fun _ _ d c => ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (monicOf K d) Finset.univ;
  let vecFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.image (Fin d → K) (Polynomial K) (Classical.decEq _) (polyVec K d) Finset.univ;
  let primeFinset : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (d : ℕ), Finset (Polynomial K) :=
    fun K _ _ _ d => @Finset.filter (Polynomial K) (fun P => Irreducible P) (Classical.decPred _) (monicFinset K d);
  let isHayesChar : ∀ (K : Type) [Field K], Polynomial K → ℕ → (Polynomial K → ℂ) → Prop :=
    fun K _ D l chi => chi 1 = 1 ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → chi (A * B) = chi A * chi B) ∧
      (∀ A : Polynomial K, A.Monic → ¬IsCoprime A D → chi A = 0) ∧
      (∀ A : Polynomial K, A.Monic → IsCoprime A D → ‖chi A‖ = 1) ∧
      (∀ A B : Polynomial K, A.Monic → B.Monic → D ∣ (A - B) →
        (∀ i : ℕ, i ≤ l → A.reverse.coeff i = B.reverse.coeff i) → chi A = chi B);
  let fMu : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let fLam : ∀ (K : Type) [Field K] [DecidableEq K], Polynomial K → ℝ := fun _ _ _ F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (C ε : ℝ) (isLam : Bool),
    3 ≤ ringChar K → 0 < C → 0 < ε →
    let q : ℕ := Fintype.card K;
    let f : Polynomial K → ℝ := fun F => if isLam then fLam K F else fMu K F;
    ∃ C₀ > (0 : ℝ), ∃ n₀ : ℕ, ∀ (n m l : ℕ) (D W r₀ : Polynomial K) (chi : Polynomial K → ℂ),
      n₀ ≤ n → 1 ≤ m → m ≤ n → D.Monic → W.Monic →
      (D.natDegree + W.natDegree + l : ℝ) ≤ C * (n : ℝ) →
      isHayesChar K D l chi →
      (((∃ A : Polynomial K, A.Monic ∧ IsCoprime A D ∧ chi A ≠ 1) →
        ‖∑ P ∈ primeFinset K m, chi P‖ ≤ C₀ * ((n + 1 : ℕ) : ℝ) * (q : ℝ) ^ ((m : ℝ) / 2)) ∧
       ‖∑ F ∈ (@Finset.filter (Polynomial K) (fun F => IsCoprime F W) (Classical.decPred _) (monicFinset K m)), (f F : ℂ) * chi F‖
         ≤ C₀ * (q : ℝ) ^ ((m : ℝ) / 2 + ε * (n : ℝ)) ∧
       (∀ (lam₀ : K) (h t : Polynomial K), lam₀ ≠ 0 → t.Monic → IsCoprime t h →
         (D.natDegree + t.natDegree : ℝ) ≤ C * (n : ℝ) → (l : ℝ) ≤ C * (n : ℝ) →
         ∀ (ω : ℕ → K),
         |∑ F ∈ (@Finset.filter (Polynomial K) (fun F => D ∣ (F - r₀) ∧ t ∣ (Polynomial.C lam₀ * F + h) ∧ ∀ i ≤ l, F.reverse.coeff i = ω i) (Classical.decPred _) (monicFinset K n)), f (Polynomial.C lam₀ * F + h)|
           ≤ C₀ * (q : ℝ) ^ (((n - t.natDegree : ℕ) : ℝ) / 2 + ε * (n : ℝ)))))
)) := by
  classical
  intro claim
  obtain ⟨C,_,n₀,hb⟩ := claim (ZMod 3) 1 (1/12) false
    (by rw [ZMod.ringChar_zmod_n]) (by norm_num) (by norm_num)
  apply UnboundedShift.impossible C n₀
  intro n hn hn' h
  have h1 := hb n 1 0 1 1 0 (fun _ => 1) hn le_rfl hn' Polynomial.monic_one
    Polynomial.monic_one (by simp)
    (by simp [isCoprime_one_right])
  have h2 := h1.2.2 1 h 1 one_ne_zero Polynomial.monic_one (isCoprime_one_left)
    (by simp) (by simp) (fun _ => 1)
  let U := @Finset.image (Fin n → ZMod 3) UnboundedShift.R (Classical.decEq _)
    (fun c => Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
    Finset.univ
  have he : U = UnboundedShift.layer n := by
    unfold U UnboundedShift.layer FqtBezoutUnitsAndProgressionAvgAux.mon
      FqtBezoutUnitsAndProgressionAvgAux.low
    rw [Finset.image_image]
    ext F
    simp only [Finset.mem_image,Function.comp_apply]
  have ht : @Finset.filter UnboundedShift.R
      (fun F => (1:UnboundedShift.R) ∣ (F - 0) ∧
        (1:UnboundedShift.R) ∣ (Polynomial.C 1 * F + h) ∧
        ∀ i ≤ (0:ℕ), F.reverse.coeff i = 1) (Classical.decPred _) U =
        UnboundedShift.layer n := by
    rw [he]
    ext F
    simp only [Finset.mem_filter]
    refine ⟨fun t => t.1,fun hF => ⟨hF,?_⟩⟩
    refine ⟨one_dvd _,one_dvd _,?_⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,Polynomial.coeff_reverse,Polynomial.revAt_zero]
    exact (FqtBezoutUnitsAndProgressionAvgAux.mem_mon_iff.mp hF).1.coeff_natDegree
  change |∑ F ∈ (@Finset.filter UnboundedShift.R
      (fun F => (1:UnboundedShift.R) ∣ (F - 0) ∧
        (1:UnboundedShift.R) ∣ (Polynomial.C 1 * F + h) ∧
        ∀ i ≤ (0:ℕ), F.reverse.coeff i = 1) (Classical.decPred _) U),
      UnboundedShift.mob (Polynomial.C 1 * F + h)| ≤
    C * (Fintype.card (ZMod 3) : ℝ) ^ (((n - (1:UnboundedShift.R).natDegree : ℕ) : ℝ) / 2 +
      1/12 * (n:ℝ)) at h2
  rw [ht] at h2
  simpa only [map_one,one_mul,Polynomial.natDegree_one,Nat.sub_zero,ZMod.card,
    Nat.cast_ofNat] using h2
