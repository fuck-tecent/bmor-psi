import Conjectures.Goldbach.Anon16Fermat5p31.Part8Core
import Conjectures.Goldbach.Anon16Fermat5p31.Part7Class

namespace Fermat531.UnitCert
open NumberField NumberField.InfinitePlace Fermat531.Cert
variable {K : Type*} [Field K] [NumberField K]

theorem unit_rank (hd : Module.finrank ℚ K = 31)
    {x : K} (hx : x^31=2) : NumberField.Units.rank K = 15 := by
  classical
  obtain ⟨pb,_,hgen⟩ := has_power_basis hd hx
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro f g
    apply Subtype.ext
    have he : f.2.embedding x = g.2.embedding x := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (31:ℕ))).injective
      change f.2.embedding x ^ 31 = g.2.embedding x ^ 31
      rw [← map_pow,← map_pow,hx,map_ofNat,map_ofNat]
    have hc : f.val.toRatAlgHom = g.val.toRatAlgHom := by
      apply pb.algHom_ext
      change f.val pb.gen = g.val pb.gen
      rw [hgen,←f.2.coe_embedding_apply,←g.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

variable (K) in
abbrev Bucket := NumberField.Units.torsion K × (Fin (NumberField.Units.rank K) → Bool)

noncomputable local instance : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _

theorem bucket_card (hd : Module.finrank ℚ K = 31)
    (hr : NumberField.Units.rank K = 15) : Fintype.card (Bucket K) = 65536 := by
  classical
  have ht : Fintype.card (NumberField.Units.torsion K) = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hd];decide)
  rw [Fintype.card_prod,ht,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,hr]
  decide

noncomputable def bucketRep (c : Bucket K) : (𝓞 K)ˣ :=
  c.1.val * ∏ i, if c.2 i then NumberField.Units.fundSystem K i else 1

theorem zpow_parity {G : Type*} [CommGroup G] (a : G) (n : ℤ) :
    a^n = (if decide (n % 2 = 1) then a else 1) * (a^(n / 2))^2 := by
  have h : a^n = a^(n % 2) * (a^(n / 2))^2 := by
    rw [←zpow_natCast,←zpow_mul,←zpow_add]
    congr 1
    norm_num
    omega
  rw [h]
  split
  · rename_i hh
    rw [of_decide_eq_true hh,zpow_one]
  · rename_i hh
    have hh' : n % 2 ≠ 1 := by simpa using hh
    rw [show n % 2 = 0 by omega,zpow_zero]

theorem bucket_exists (u : (𝓞 K)ˣ) : ∃ c : Bucket K, ∃ v : (𝓞 K)ˣ, u = bucketRep c * v^2 := by
  obtain ⟨⟨ζ,e⟩,hu,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  refine ⟨(ζ,fun i => decide (e i % 2 = 1)),∏ i, NumberField.Units.fundSystem K i ^ (e i / 2),?_⟩
  change u = ζ.val * ∏ i, NumberField.Units.fundSystem K i ^ (e i) at hu
  rw [hu,bucketRep,mul_assoc,←Finset.prod_pow,←Finset.prod_mul_distrib]
  exact congrArg (ζ.val * ·) (Finset.prod_congr rfl (fun i _ => zpow_parity _ _))

theorem cover (hd : Module.finrank ℚ K = 31) (hr : NumberField.Units.rank K = 15)
    {I : Type*} [Fintype I] (hc : Fintype.card I = 65536) (f : I → (𝓞 K)ˣ)
    (hinj : ∀ i j, i ≠ j → ∀ v : (𝓞 K)ˣ, f i * f j ≠ v^2)
    (u : (𝓞 K)ˣ) : ∃ i, ∃ v : (𝓞 K)ˣ, u = f i * v^2 := by
  classical
  choose t v hv using fun i => bucket_exists (f i)
  have hi : Function.Injective t := by
    intro i j he
    by_contra hh
    apply hinj i j hh (bucketRep (t j)*v i*v j)
    rw [hv i,hv j,he]
    simp only [sq]
    ac_rfl
  have hs := ((Fintype.bijective_iff_injective_and_card t).mpr
    ⟨hi,hc.trans (bucket_card hd hr).symm⟩).2
  obtain ⟨c,w,hw⟩ := bucket_exists u
  obtain ⟨i,hi'⟩ := hs c
  refine ⟨i,w/(v i),?_⟩
  rw [hw,hv i,hi',div_pow]
  simp [mul_assoc]

end Fermat531.UnitCert

section
namespace Fermat531.C31
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat531.C31

namespace Fermat531.C31
open NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]

structure Supported (z : K) : Prop where
  nz : z ≠ 0
  evenVal : ∀ w : HeightOneSpectrum (𝓞 K), (5:𝓞 K) ∉ w.asIdeal → IsSquare (w.valuation K z)
  norm : IsSquare (Algebra.norm ℚ z) ∨ IsSquare (-Algebra.norm ℚ z)

theorem Supported.mul {z w : K} (hz : Supported z) (hw : Supported w) : Supported (z*w) := by
  refine ⟨mul_ne_zero hz.nz hw.nz,fun v h => ?_,?_⟩
  · rw [map_mul]
    exact (hz.evenVal v h).mul (hw.evenVal v h)
  rw [map_mul]
  rcases hz.norm with h|h <;> rcases hw.norm with k|k
  · exact Or.inl (h.mul k)
  · exact Or.inr (by simpa only [mul_neg] using h.mul k)
  · exact Or.inr (by simpa only [neg_mul] using h.mul k)
  · exact Or.inl (by simpa only [neg_mul_neg] using h.mul k)

theorem of_divisor {c : 𝓞 K} (hd : c ∣ 5) (hn : IsSquare (Algebra.norm ℤ c)) :
    Supported (c:K) := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hd
  refine ⟨by simpa using hc,fun w h => ?_, Or.inl ?_⟩
  · have hm : c ∉ w.asIdeal := fun hh => h (Ideal.mem_of_dvd w.asIdeal hd hh)
    rw [RingOfIntegers.coe_eq_algebraMap,w.valuation_eq_one_iff_notMem.mpr hm]
    exact IsSquare.one
  rw [← Algebra.coe_norm_int]
  exact hn.map (Int.castRingHom ℚ)

def BasisRow (b : 𝓞 K) (r : ℕ) : Prop :=
  ∃ c : 𝓞 K, Supported (c:K) ∧ ¬ b ∣ c ∧ Gap b r c

def Rows (b : 𝓞 K) (s : ℕ) (I : Type) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ (26-s) ∧ ∃ f : I → 𝓞 K, (∃ i, f i = 1) ∧
    (∀ i, Supported (f i:K) ∧ ¬ b ∣ f i) ∧
    ∀ i j, i ≠ j → ∃ n, s ≤ n ∧ n < 26 ∧ Gap b n (f i*f j)

theorem rows_step {b : 𝓞 K} {I : Type} [Fintype I] {r : ℕ}
    (hp : Prime b) (hr : r < 26) (h : BasisRow b r) (hf : Rows b (r+1) I) :
    Rows b r (Bool × I) := by
  obtain ⟨u,hsu,hu,hg⟩ := h
  obtain ⟨hc,g,⟨i0,h0⟩,hn,hs⟩ := hf
  have hh (i j : I) : Gap b r (u*(g i*g j)) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hg.mul_square hp (hn j).2
    obtain ⟨n,hl,_,hij⟩ := hs i j he
    exact hg.mul_of_lt hij hp (fun h => (hp.dvd_or_dvd h).elim (hn i).2 (hn j).2) hl
  refine ⟨?_,fun p => if p.1 then u*g p.2 else g p.2,⟨(false,i0),h0⟩,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,show 26-r=26-(r+1)+1 by omega,pow_succ']
  · rintro ⟨a,i⟩
    cases a
    · exact hn i
    · change Supported ((u*g i : 𝓞 K):K) ∧ ¬ b ∣ u*g i
      rw [RingOfIntegers.coe_eq_algebraMap,map_mul]
      exact ⟨hsu.mul (hn i).1, fun h => (hp.dvd_or_dvd h).elim hu (hn i).2⟩
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hl,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',hij⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r (g i*(u*g j))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r (u*g i*g j)
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hl,hn',hij⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b n (u*g i*(u*g j))
    rw [show u*g i*(u*g j) = g i*g j*u^2 by ring]
    exact hij.mul_square hp hu

theorem rows_full {b : 𝓞 K} (hp : Prime b) (h : ∀ r < 26, BasisRow b r) :
    ∃ (I : Type) (_ : Fintype I), Rows b 0 I := by
  suffices ∀ s, s ≤ 26 → ∃ (I : Type) (_ : Fintype I), Rows b s I from this 0 (by decide)
  intro s hs
  induction hs using Nat.decreasingInduction with
  | self =>
    refine ⟨Unit,inferInstance,by simp,fun _ => 1,⟨(),rfl⟩,fun i => ?_,fun i j h => False.elim (h (Subsingleton.elim i j))⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_one]
    exact ⟨⟨one_ne_zero,fun w _ => by rw [map_one];exact IsSquare.one,
      Or.inl (by rw [map_one];exact IsSquare.one)⟩,mt isUnit_of_dvd_one hp.not_isUnit⟩
  | of_succ s hs ih =>
    obtain ⟨I,hI,hf⟩ := ih
    exact ⟨Bool × I,inferInstance,rows_step hp hs (h s hs) hf⟩

end Fermat531.C31
