import Conjectures.Goldbach.C2portTwins.Channels

-- SuperPolyChar2.Part63CompactAxisEndpoint from Changlong Du, adapted as indicated at the entry.
section Part63CompactAxisEndpoint
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B GoldbachF2tExp2CorrAux.Part27a3A GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part34 Part36b1b
open scoped Classical
noncomputable section
noncomputable local instance twinPort8x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (Polynomial.degreeLT L i) := fintypeDegreeLTK L i
noncomputable local instance twinPort8x1 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {d l a J k r m n v H D C z : ℕ} {h : K[X]} {ρ : Fin J → ℕ}


set_option maxHeartbeats 4000000 in
theorem compact_axis_signed_cross_bound (j₀ : Fin J) (hinj : Function.Injective ρ)
    (hh : h.degree < (n:WithBot ℕ)) (hn : 4 ≤ n) (hn' : d+l+a=n)
    (hm : r+2*m=a+1) (hk : r+a=2*k+1) (hz : 16*n/J ≤ r)
    (hρ : ∀ i, 0 < ρ i ∧ d+r+v < 2*(J*ρ i) ∧ 3*ρ i < m ∧ 2*ρ i < r)
    (ht : (∑ i, ρ i) = d+r+v)
    (hH : 1 ≤ H) (hv : 6*H+2 ≤ v) (hpoly : 8*n ≤ qK K^D)
    (hD : (2*D+1)*8^(2*J+1) ≤ H)
    (hbH : (Nat.clog 2 n)^2+2*D ≤ H/3)
    (hsch : ∀ r d u : ℕ, 16*n/J ≤ r → d+r+v < 2*(J*u) → 6*H+2 ≤ u ∧ 4*n ≤ qK K^u)
    (β : K[X] → ℂ) (tag : K[X] → K[X] → ℂ)
    (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ)
    (hTag : ∀ M F : K[X], F ≠ 0 → tag M F = compactAxisShortTag L γ M F)
    (hL : ∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z)
    (hβ : ∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C)
    (hγ : ∀ M, ∀ E ∈ L M,
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C)
    {R t : ℝ} (hR : 0 < R) (ht' : (qK K:ℝ)^(z+1) ≤ t)
    (hτ : ∀ f : K[X], f.Monic → f.natDegree ≤ n → compactDivisorMass f ≤ R)
    (hshort : 2*z ≤ H) :
    let S := (range ((Nat.clog 2 n)^2+1)).filter fun b => 2*b+l ≤ d
    let W := R^C*(n:ℝ)^(3*J)
    let G := t*R^(2*C)
    compactAxisSignedCross ρ S d l a r β tag h ≤
      2*(W^2*G^2*((qK K:ℝ)^D)⁻¹) := by
  intro S W G
  have h0 := hρ j₀
  have hr : 0 < r := by omega
  have hrr : r ≤ a+1 := by omega
  have hsize : z ≤ n := by
    have h' := (hsch r d _ hz h0.2.1).1
    omega
  have hρ' (i) : 0 < ρ i ∧ ρ i ≤ n ∧ 4*n ≤ qK K^ρ i := by
    have hi := hρ i
    exact ⟨hi.1,by omega,(hsch r d _ hz hi.2.1).2⟩
  rw [compactAxisSignedCross,compact_axis_cross_identity ρ S d l β tag h hm hk]
  refine compact_axis_outer_bound ρ S d l a r k m β tag h
    (fun b hb => (mem_filter.mp hb).2) hr (by positivity) ?_
  intro b hb s M u π hπ Q₀ _ Q₁ hQ
  have hb' := (mem_filter.mp hb).2
  have hbs : s.val.natDegree ≤ (Nat.clog 2 n)^2 := by
    rw [s.property.2]
    exact Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hb).1)
  have hd : 2*s.val.natDegree+(d-2*b) = d := by rw [s.property.2]; omega
  let Q : Fin 2 → K[X] := ![Q₀.val,Q₁.val]
  have hQm (i : Fin 2) : IsMonicOfDegree (Q i) (d-2*b) := by
    fin_cases i
    · exact ⟨Q₀.property.2,Q₀.property.1⟩
    · exact ⟨Q₁.property.2,Q₁.property.1⟩
  have hne : Q 0 ≠ Q 1 := fun he => (mem_erase.mp hQ).1 (Subtype.ext he.symm)
  have hM : IsMonicOfDegree M.val l := ⟨M.property.2,M.property.1⟩
  obtain ⟨hpm,hpd,hpi⟩ := mem_monicIrredFinsetK.mp hπ
  have hpm' : IsMonicOfDegree π r := ⟨hpd,hpm⟩
  have hG : (∑ E ∈ L M.val, ‖γ M.val E‖) ≤ G := by
    have hE (E) (hE : E ∈ L M.val) : compactDivisorMass E ≤ R :=
      hτ E (hL _ E hE).1 ((hL _ E hE).2.trans hsize)
    refine (compact_axis_short_tag_norm _ γ
      (hτ M.val M.property.1 (by rw [M.property.2]; omega)) hE (hγ M.val)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hcard := compact_axis_label_card (L M.val) (fun E hE => (hL _ E hE).2)
    exact (show ((L M.val).card:ℝ) ≤ (qK K:ℝ)^(z+1) by exact_mod_cast hcard).trans ht'
  have hW (U : MonicDegK K k) (i) :
      ‖compactAxisFrozen ρ β s.val (Q i) h M.val π a U‖ ≤ W := by
    have hDg : (s.val^2*Q i).natDegree = d := by
      rw [(s.property.1.pow 2).natDegree_mul (hQm i).monic,natDegree_pow,(hQm i).natDegree_eq,hd]
    have hDm := (s.property.1.pow 2).mul (hQm i).monic
    refine (compact_axis_frozen_norm_le β U s.property.1 (hQm i).monic hM hpm' hh
      hk hrr hn (by rwa [hDg]) hρ').trans ?_
    exact mul_le_mul_of_nonneg_right ((hβ ⟨_,hDm,hDg⟩).trans
      (pow_le_pow_left₀ (compactDivisorMass_nonneg _) (hτ _ hDm (by omega)) _)) (by positivity)
  exact (le_abs_self _).trans (compact_axis_scheduled_pair j₀ hinj s.property.1 hQm hne
    hM hpm' hpi hh (by omega) hd hn' hbs hm hk hz (fun i => (hρ i).2) ht
    hH hv hpoly hD hbH hsch L γ (hTag M.val) (fun E he =>
      ⟨(hL _ E he).1,(Nat.mul_le_mul_left _ (hL _ E he).2).trans hshort⟩)
    (fun U _ => hW U) hG)


set_option maxHeartbeats 4000000 in
theorem compact_axis_long_uniform (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {J : ℕ} (hJ : 0 < J) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → 68*n ≤ J*(n-2*d) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], h ≠ 0 → h.degree < (n:WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^n‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨R,hR,N₁,hN₁⟩ := compact_axis_pair_params hJ
  obtain ⟨N₂,hN₂⟩ := compact_axis_offdiagonal_uniform K hJ C B
  let p := compactAxisAlphaCut (B+1+1) (2*C+2) C
  have hq : 2 ≤ qK K := Fintype.one_lt_card
  have hq' : (1:ℝ) < qK K := by exact_mod_cast hq
  obtain ⟨δ,hδ,hδR,habs⟩ := compact_axis_gain_absorb (qK K:ℝ) hq' hR J C (2*(B+p)+2)
  obtain ⟨A,hA,hτ⟩ := compact_axis_tau_envelope K hδ
  obtain ⟨N₃,hN₃⟩ := habs A hA
  refine ⟨δ,hδ,max 4 (max N₁ (max N₂ N₃)),?_⟩
  intro n hn d l z hg hw hz h hne hh α β L γ hα hβ hL hγ
  obtain ⟨hn₀,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn''⟩ := max_le_iff.mp hn'
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn''
  obtain ⟨v,H,D,hJv,hH,hv,_,hRD,hpoly,hD,hbH,hsch⟩ := hN₁ n hn₁ _ hq
  obtain ⟨r,k,m,hr,_,_,ha,hm,hk,hmon,ht,hρ,hpay⟩ := hN₂ n hn₂ d l v hg hw hJv
  let T : K[X] → K[X] → Finset K[X] := fun M F =>
    if F = 0 then ∅ else (L M).filter (fun E => E ∣ F)
  have hT (M F) : T M F ⊆ monicDivisorsK F := by
    by_cases hf : F = 0
    · simp [T,hf]
    intro E hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact (mem_monicDivisorsK hf).mpr ⟨(hL _ _ (mem_filter.mp hE).1).1,(mem_filter.mp hE).2⟩
  have hTag (M F : K[X]) (hf : F ≠ 0) :
      compactAxisTag T γ M F = compactAxisShortTag L γ M F := by
    simp only [compactAxisTag,T,ite_eq_right hf,compactAxisShortTag]
  have hsame : compactAxisCoupled h α β (compactAxisShortTag L γ) =
      compactAxisCoupled h α β (compactAxisTag T γ) := by
    funext D₀ A₀ M F
    by_cases hf : F = 0
    · simp [compactAxisCoupled,hf,muK_zero]
    · simp only [compactAxisCoupled,hTag M F hf]
  have hγ' (M F) (E) (hE : E ∈ T M F) :
      ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C := by
    by_cases hf : F = 0
    · simp [T,hf] at hE
    rw [show T M F = (L M).filter (fun E => E ∣ F) from ite_eq_right hf] at hE
    exact hγ _ _ (mem_filter.mp hE).1
  have hshort : 2*z ≤ H := by
    have hRD' : (n:ℝ) ≤ (R:ℝ)*D := by exact_mod_cast hRD
    have hsz : (2:ℝ)*(z:ℝ) ≤ D := by
      calc
        (2:ℝ)*(z:ℝ) ≤ 2*δ*n := by linarith only [hz]
        _ ≤ 2*δ*((R:ℝ)*D) := mul_le_mul_of_nonneg_left hRD' (by positivity)
        _ ≤ D := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hδR
    have hd : 2*z ≤ D := by exact_mod_cast hsz
    omega
  have hq0 : 0 < (qK K:ℝ) := zero_lt_one.trans hq'
  have hcard : (qK K:ℝ)^(z+1) ≤ (qK K:ℝ)^(δ*(n:ℝ)) := by
    rw [← Real.rpow_natCast (qK K:ℝ) (z+1),Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_le hq'.le hz
  rw [hsame]
  refine (hpay h hne hh α β T γ hα hβ hT hγ').2 ?_
  exact (compact_axis_signed_cross_bound ⟨0,hJ⟩ hmon.injective hh hn₀ ha hm hk hr hρ ht
    hH hv hpoly hD hbH hsch β _ L γ hTag hL hβ hγ
    (mul_pos hA (Real.rpow_pos_of_pos hq0 _)) hcard (hτ n) hshort).trans
      (hN₃ n hn₃ D hRD)


set_option maxHeartbeats 4000000 in
theorem compact_axis_long_delta (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {ε : ℝ} (hε : 0 < ε) (C B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d l z : ℕ,
    3*(Nat.clog 2 n)^2+l ≤ d → (d:ℝ) ≤ (1/2-ε)*(n:ℝ) → (z:ℝ)+1 ≤ δ*(n:ℝ) →
    ∀ h : K[X], h ≠ 0 → h.degree < (n:WithBot ℕ) →
    ∀ (α β : K[X] → ℂ) (L : K[X] → Finset K[X]) (γ : K[X] → K[X] → ℂ),
    (∀ A : MonicDegK K (l+(n-d-l)), ‖α A.val‖ ≤ compactDivisorMass A.val ^ C) →
    (∀ D : MonicDegK K d, ‖β D.val‖ ≤ compactDivisorMass D.val ^ C) →
    (∀ M, ∀ E ∈ L M, E.Monic ∧ E.natDegree ≤ z) →
    (∀ M, ∀ E ∈ L M, ‖γ M E‖ ≤ compactDivisorMass M ^ C * compactDivisorMass E ^ C) →
    ‖compactAxisSourceSum h (univ : Finset (MonicDegK K d)) l (n-d-l)
      (compactAxisCoupled h α β (compactAxisShortTag L γ)) / (qK K:ℂ)^n‖ * (n:ℝ)^B ≤ 1 := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (34/ε)
  have hJ' : 0 < J := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 34/ε) hJ)
  have hp := (div_le_iff₀ hε).mp hJ
  obtain ⟨δ,hδ,N,hN⟩ := compact_axis_long_uniform K hJ' C B
  refine ⟨δ,hδ,N,?_⟩
  intro n hn d l z hg hd
  have hpos : (0:ℝ) ≤ n := by positivity
  have h₂ : 2*d ≤ n := by
    have hhalf : 2*(d:ℝ) ≤ (n:ℝ) := by nlinarith [mul_nonneg hε.le hpos]
    exact_mod_cast hhalf
  have hwin : 68*(n:ℝ) ≤ (J:ℝ)*((n:ℝ)-2*d) := by
    calc
      68*(n:ℝ) ≤ (J:ℝ)*(2*ε*n) := by nlinarith only [mul_le_mul_of_nonneg_right hp hpos]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
  have hb : 68*n ≤ J*(n-2*d) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h₂,Nat.cast_mul]
    norm_num
    exact hwin
  exact hN n hn d l z hg hb

end
end SuperPolyChar2.Part63
end Part63CompactAxisEndpoint

-- SuperPolyChar2.Part63CompactAxisFar from Changlong Du, adapted as indicated at the entry.
section Part63CompactAxisFar
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
noncomputable local instance twinPort9x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]


set_option maxHeartbeats 4000000 in
theorem compact_axis_far_shape {h : K[X]} {d l n : ℕ}
    (hd : h.degree < n) (hle : d+l ≤ n) :
    CompactBrunAxisShape n h d l 0 (moveCofactorCell n h d l) := by
  have he : moveCofactorCell n h d l =
      movingGatedBracket n h (compactBrunPlain d) (compactBrunPlain l) := by
    unfold moveCofactorCell movingGatedBracket compactBrunPlain
    refine sum_congr rfl fun F _ => ?_
    have hG : (F.val+h).Monic ∧ (F.val+h).natDegree = n := (monicMovingShift hd F).property
    rw [compactBrunRow_mu F.property.1 F.property.2 (by omega : d ≤ n),
      compactBrunRow_mu hG.1 hG.2 (by omega : l ≤ n)]
  rw [he]
  exact compact_axis_plain_shape hd hle


set_option maxHeartbeats 4000000 in
theorem compact_axis_far_power {δ : ℝ} (hδ : 0 < δ) (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ d l : ℕ, (d:ℝ) ≤ (1/2-δ)*n → 3*(Nat.clog 2 n)^2+l ≤ d →
      |moveCofactorCell n h d l / (qK K:ℝ)^n| * (n:ℝ)^B ≤ 1 := by
  obtain ⟨σ,hσ,N,hN⟩ := compact_axis_long_delta K hδ 2 B
  obtain ⟨N',hN'⟩ := exists_nat_ge (1/σ)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop N'] with n hn hn'
  intro h hne hh d l hd hgap
  have hz : (0:ℝ)+1 ≤ σ*n := by
    rw [zero_add,mul_comm]
    exact (div_le_iff₀ hσ).mp (hN'.trans (Nat.cast_le.mpr hn'))
  have hle : d+l ≤ n := by
    have h₂ : 2*d ≤ n := by
      exact_mod_cast (show 2*(d:ℝ) ≤ n by
        nlinarith [mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)])
    omega
  obtain ⟨α,β,L,γ,hα,hβ,hL,hγ,hb⟩ := compact_axis_far_shape hh hle
  have hcert := hN n hn d l 0 hgap hd (by simpa using hz) h hne hh α β L γ hα hβ hL hγ
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (qK K:ℝ)^n),← Real.norm_eq_abs,
    ← Complex.norm_real,hb]
  rw [norm_div,norm_pow,Complex.norm_natCast] at hcert
  exact hcert


set_option maxHeartbeats 4000000 in
def compactAxisFar (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*n ∧ (p.2:ℝ) ≤ (1/2-δ)*n ∧
      (3*(Nat.clog 2 n)^2+p.1 ≤ p.2 ∨ 3*(Nat.clog 2 n)^2+p.2 ≤ p.1)


set_option maxHeartbeats 4000000 in
theorem compactAxisFar_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactAxisFar δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n|) < ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (4/ε)
  filter_upwards [compact_axis_far_power (K:=K) hδ 5,
    eventually_ge_atTop b, eventually_ge_atTop 1] with n hv hn hn₁
  intro h hne hd S hS
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hn0 : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hε' : 4/(n:ℝ) < ε := by
    rw [div_lt_iff₀ hn0,mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hn))
  let A := fun p : ℕ × ℕ => |moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n|
  have hcell (p) (hp : p ∈ S) : A p ≤ 1/(n:ℝ)^5 := by
    rw [le_div_iff₀ (by positivity)]
    obtain ⟨hl,hr,hgap⟩ := (mem_filter.mp (hS hp)).2
    rcases hgap with hleft|hright
    · unfold A moveCofactorCell
      rw [movingGatedBracket_comm hd]
      exact hv h hne hd p.2 p.1 hr hleft
    · exact hv h hne hd p.1 p.2 hl hright
  have hcard : (S.card:ℝ) ≤ (2*n:ℝ)^2 := by
    have hsub : S ⊆ ((range (n+1)) ×ˢ (range (n+1))) :=
      fun _ hp => (mem_filter.mp (hS hp)).1
    have hc := card_le_card hsub
    rw [card_product,card_range,← sq] at hc
    exact_mod_cast hc.trans (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) 2)
  refine lt_of_le_of_lt ?_ hε'
  calc
    _ ≤ (n:ℝ)^2 * ∑ _ ∈ S, 1/(n:ℝ)^5 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hcell) (sq_nonneg _)
    _ ≤ (n:ℝ)^2 * ((2*n:ℝ)^2 * (1/(n:ℝ)^5)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
        (sq_nonneg _)
    _ = 4/(n:ℝ) := by field_simp; ring


set_option maxHeartbeats 4000000 in
theorem compactAxisFar_smooth_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactAxisFar δ n, ∀ x : ℝ,
      |(∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
        moveCofactorCell n h p.1 p.2) / ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compactAxisFar_uniform (K:=K) hδ (by positivity : 0 < ε/9)] with n hn
  intro h hh S hS x
  have hb := hn h hh.1 hh.2.1 S hS
  have hl := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl
  let A (p : ℕ × ℕ) := moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n
  let w := s86SmoothDegreeWeight x n
  rw [← div_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |w p.1 * w p.2 * A p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |A p| := by
      refine sum_le_sum fun p _ => ?_
      have hw (d : ℕ) : w d ≤ n :=
        (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [abs_mul,abs_of_nonneg (mul_nonneg (s94_smooth_weight_nonneg x n p.1)
        (s94_smooth_weight_nonneg x n p.2)),pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hw _) (hw _)
        (s94_smooth_weight_nonneg x n p.2) (by positivity)) (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |A p| := (mul_sum ..).symm
    _ < ε/9 := hb
    _ ≤ ε * movingSingular h := by nlinarith

end
end SuperPolyChar2.Part63
end Part63CompactAxisFar

-- SuperPolyChar2.Part63CompactAxisPartition from Changlong Du, adapted as indicated at the entry.
section Part63CompactAxisPartition
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical Topology
noncomputable section
noncomputable local instance twinPort10x0 (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {δ x : ℝ}

set_option maxHeartbeats 4000000 in
def compactAxisBox (δ : ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun p =>
    (p.1:ℝ) ≤ (1/2-δ)*n ∧ (p.2:ℝ) ≤ (1/2-δ)*n

set_option maxHeartbeats 4000000 in
def compactAxisBoxLow (δ : ℝ) (n : ℕ) :=
  (compactAxisBox δ n \ compactAxisFar δ n) \ compactBrunThinSeam δ n

set_option maxHeartbeats 4000000 in
def compactAxisBoxThin (δ : ℝ) (n : ℕ) :=
  (compactAxisBox δ n \ compactAxisFar δ n) ∩ compactBrunThinSeam δ n

set_option maxHeartbeats 4000000 in
def compactAxisPiece (x : ℝ) (n : ℕ) (h : K[X]) (S : Finset (ℕ × ℕ)) : ℝ :=
  (∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
    moveCofactorCell n h p.1 p.2) / s86MovingScale n h

set_option maxHeartbeats 4000000 in
theorem compactAxisBoxLow_small (hu : 1 ≤ Nat.clog 2 n)
    (hn : 300*(Nat.clog 2 n)^2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ compactAxisBoxLow δ n) :
    100*p.1 ≤ 11*n ∧ 100*p.2 ≤ 11*n := by
  obtain ⟨hrem,hthin⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hfar⟩ := Finset.mem_sdiff.mp hrem
  obtain ⟨hidx,ha,hb'⟩ := mem_filter.mp hb
  have hleft : p.1 < 3*(Nat.clog 2 n)^2+p.2 :=
    lt_of_not_ge fun h => hfar (mem_filter.mpr ⟨hidx,ha,hb',Or.inr h⟩)
  have hright : p.2 < 3*(Nat.clog 2 n)^2+p.1 :=
    lt_of_not_ge fun h => hfar (mem_filter.mpr ⟨hidx,ha,hb',Or.inl h⟩)
  have hh : (Nat.clog 2 n)^2 ≤ (Nat.clog 2 n)^4 :=
    Nat.pow_le_pow_right hu (by decide)
  have hlow : 10*p.1 < n ∨ 10*p.2 < n := by
    by_contra! hc
    exact hthin (mem_filter.mpr ⟨hidx,hc.1,hc.2,ha,hb',by omega,by omega⟩)
  omega

set_option maxHeartbeats 4000000 in
private theorem compact_axis_box_vanish (hx : 0 < x) (hn : 0 < n) {i : ℕ}
    (hi : ¬(i:ℝ) ≤ (1/2-1/x)*n) : s86SmoothDegreeWeight x n i = 0 := by
  apply s86SmoothDegreeWeight_zero_of_near
  rw [← le_div_iff₀ hx]
  have hi' : 1/2-1/x < (i:ℝ)/n :=
    (lt_div_iff₀ (by positivity)).mpr (lt_of_not_ge hi)
  linarith

set_option maxHeartbeats 4000000 in
theorem compact_axis_box_split (hx : 0 < x) (hn : 0 < n) {h : K[X]} (hd : h.degree < n) :
    movingGatedBracket n h
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n))
      (movingSmoothCofactor n (s86SmoothDegreeWeight x n)) / s86MovingScale n h =
    compactAxisPiece x n h (compactAxisBoxLow (1/x) n) +
    compactAxisPiece x n h (compactAxisBoxThin (1/x) n) +
    compactAxisPiece x n h (compactAxisFar (1/x) n) := by
  let f := fun p : ℕ × ℕ => s86SmoothDegreeWeight x n p.1 *
    s86SmoothDegreeWeight x n p.2 * moveCofactorCell n h p.1 p.2
  let B := compactAxisBox (1/x) n
  let F := compactAxisFar (1/x) n
  let T := compactBrunThinSeam (1/x) n
  have hF : F ⊆ B := by
    intro p hp
    obtain ⟨hidx,ha,hb,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hidx,ha,hb⟩
  have hcut : (∑ p ∈ (range (n+1)) ×ˢ (range (n+1)), f p) = ∑ p ∈ B, f p := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro p hp hout
    by_cases hi : (p.1:ℝ) ≤ (1/2-1/x)*n
    · have hj : ¬(p.2:ℝ) ≤ (1/2-1/x)*n := fun hj => hout (mem_filter.mpr ⟨hp,hi,hj⟩)
      simp only [f,compact_axis_box_vanish hx hn hj,mul_zero,zero_mul]
    · simp only [f,compact_axis_box_vanish hx hn hi,zero_mul]
  rw [s94_cofactor_cells_expansion n hd]
  unfold compactAxisPiece
  rw [← add_div,← add_div]
  apply congrArg (fun y => y / s86MovingScale n h)
  calc
    _ = ∑ p ∈ B, f p := by rw [← hcut, sum_product]
    _ = (∑ p ∈ B \ F, f p) + ∑ p ∈ F, f p := (sum_sdiff hF).symm
    _ = _ := by
      have ht : (B \ F) ∩ T ⊆ B \ F := inter_subset_left
      have he : (B \ F) \ ((B \ F) ∩ T) = (B \ F) \ T := by ext i; simp only [Finset.mem_sdiff,Finset.mem_inter]; tauto
      have hs := sum_sdiff (f:=f) ht
      rw [he] at hs
      exact congrArg (fun y => y + ∑ p ∈ F, f p) hs.symm


set_option maxHeartbeats 4000000 in
theorem compact_axis_box_low_explicit (x : ℝ) (hn : 1 ≤ n)
    (hu : 1 ≤ Nat.clog 2 n) (hl : 300*(Nat.clog 2 n)^2 ≤ n)
    {h : K[X]} (hh : MovingPrimePower.Admissible n h)
    (hcell : ∀ i j : ℕ, 100*i ≤ 11*n → 100*j ≤ 11*n →
      |moveCofactorCell n h i j / (qK K:ℝ)^n| * (n:ℝ)^5 ≤ 1) :
    |compactAxisPiece x n h (compactAxisBoxLow δ n)| ≤ 36/(n:ℝ) := by
  let S := compactAxisBoxLow δ n
  let w := s86SmoothDegreeWeight x n
  let f := fun p : ℕ × ℕ => w p.1*w p.2*(moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsmall (p : ℕ × ℕ) (hp : p ∈ S) : |f p| ≤ (n:ℝ)^2*(1/(n:ℝ)^5) := by
    obtain ⟨hi,hj⟩ := compactAxisBoxLow_small hu hl hp
    have hw (d : ℕ) : w d ≤ n :=
      (s94_smooth_weight_le_half x n d).trans (by linarith [hn0])
    unfold f
    rw [abs_mul,abs_of_nonneg
      (mul_nonneg (s94_smooth_weight_nonneg x n p.1) (s94_smooth_weight_nonneg x n p.2)),
      pow_two]
    exact mul_le_mul (mul_le_mul (hw _) (hw _) (s94_smooth_weight_nonneg x n p.2) hn0.le)
      ((le_div_iff₀ (by positivity)).mpr (hcell _ _ hi hj)) (abs_nonneg _) (by positivity)
  have hcard : (S.card:ℝ) ≤ (2*n:ℝ)^2 := by
    have hsub : S ⊆ ((range (n+1)) ×ˢ (range (n+1))) :=
      fun _ hp => (mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).1
    have hc := card_le_card hsub
    rw [card_product,card_range,← sq] at hc
    exact_mod_cast hc.trans (Nat.pow_le_pow_left (by omega : n+1 ≤ 2*n) 2)
  have hl' := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl'
  rw [compactAxisPiece,s86MovingScale,← div_div,abs_div,abs_of_pos hp,div_le_iff₀ hp,sum_div]
  simp only [mul_div_assoc (_ * _ : ℝ)]
  calc
    _ ≤ ∑ p ∈ S, |f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, (n:ℝ)^2*(1/(n:ℝ)^5) := sum_le_sum hsmall
    _ ≤ (2*n:ℝ)^2*((n:ℝ)^2*(1/(n:ℝ)^5)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4/(n:ℝ) := by field_simp; ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le


set_option maxHeartbeats 4000000 in
theorem compact_axis_box_glue
    (hlow : ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ i j : ℕ, 100*i ≤ 11*n → 100*j ≤ 11*n →
      |moveCofactorCell n h i j / (qK K:ℝ)^n| * (n:ℝ)^5 ≤ 1)
    (hthin : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ x : ℝ, |compactAxisPiece x n h S| < ε) :
    S94Splice.SignedBoxActualLimit K := by
  intro x hx ε hε
  have hx' : 0 < x := by linarith
  have hδ : 0 < 1/x := by positivity
  have hε' : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (36/(ε/3))
  filter_upwards [compactAxisFar_smooth_uniform (K:=K) hδ hε',hlow,hthin _ _ hδ hε',
    eventually_ge_atTop N,compactBrun_clog_budget] with n hf hl ht hn hu
  intro h hh
  obtain ⟨hn₁,hu,_,hpow⟩ := hu
  have hu' : 1 ≤ Nat.clog 2 n := by omega
  have hb : 300*(Nat.clog 2 n)^2 ≤ n := by
    have hsq := Nat.pow_le_pow_right hu' (by decide : 3 ≤ 7)
    rw [show (Nat.clog 2 n)^3 = (Nat.clog 2 n)^2 * Nat.clog 2 n from pow_succ _ _] at hsq
    have hten := Nat.mul_le_mul_left ((Nat.clog 2 n)^2) (show 10 ≤ Nat.clog 2 n by omega)
    omega
  have hlow' : |compactAxisPiece x n h (compactAxisBoxLow (1/x) n)| < ε/3 := by
    refine lt_of_le_of_lt (compact_axis_box_low_explicit x hn₁ hu' hb hh (hl h hh.1 hh.2.1)) ?_
    rw [div_lt_iff₀ (show (0:ℝ) < n by exact_mod_cast hn₁),mul_comm]
    exact (div_lt_iff₀ hε').mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hthin' : |compactAxisPiece x n h (compactAxisBoxThin (1/x) n)| < ε/3 :=
    ht h hh _ inter_subset_right x
  have hfar' : |compactAxisPiece x n h (compactAxisFar (1/x) n)| < ε/3 :=
    hf h hh _ (Subset.refl _) x
  have hscale : 0 < s86MovingScale n h := by
    have hh' := movingSingular_ge_ninth hh.2.2
    have hm : 0 < movingSingular h := by linarith
    have hq : 0 < (qK K:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=K))
    exact mul_pos (pow_pos hq _) hm
  rw [← abs_of_pos hscale,← abs_div,compact_axis_box_split hx' hn₁ hh.2.1]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  refine lt_of_le_of_lt (add_le_add (abs_add_le _ _) le_rfl) ?_
  linarith only [hlow',hthin',hfar']

end
end SuperPolyChar2.Part63
end Part63CompactAxisPartition

-- SuperPolyChar2.Part63CompactAxisBrunEnd from Changlong Du, adapted as indicated at the entry.
section Part63CompactAxisBrunEnd
namespace SuperPolyChar2.Part63
open Filter Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
  {n i j u R y z e : ℕ} {I : Finset K[X]} {h : K[X]}

set_option maxHeartbeats 4000000 in
private theorem compact_axis_brun_cost {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (((24*Nat.clog 2 n)*(n/(Nat.clog 2 n)^3):ℕ):ℝ)+1 ≤ η*n := by
  obtain ⟨b,hb⟩ := exists_nat_gt (48/η)
  filter_upwards [compactBrun_clog_budget,compactBrun_clog_atTop.eventually
    (eventually_ge_atTop b),eventually_ge_atTop b] with n hn hb' hnb
  let u := Nat.clog 2 n
  let L := (24*u)*(n/u^3)
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  have hb2 : (b:ℝ) ≤ (u:ℝ)^2 := by
    exact_mod_cast (show b ≤ u^2 from hb'.trans (le_self_pow₀ hu (by decide)))
  have h1 := (div_lt_iff₀ hη).mp (hb.trans_le hb2)
  have h2 := (div_lt_iff₀ hη).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have h0 : u^2 * L ≤ 24*n := by
    calc
      _ = 24*((n/u^3)*u^3) := by dsimp only [L]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  have hc : (u:ℝ)^2 * L ≤ 24*(n:ℝ) := by exact_mod_cast h0
  have hh : 48*(L:ℝ) ≤ 24*((n:ℝ)*η) := by
    calc
      _ ≤ ((u:ℝ)^2*η)*L := mul_le_mul_of_nonneg_right h1.le (by positivity)
      _ = (u:ℝ)^2*L*η := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hη.le).trans (le_of_eq (by ring))
  change (L:ℝ)+1 ≤ η*n
  linarith


set_option maxHeartbeats 4000000 in
private theorem compact_axis_brun_four_cost
    {δ : ℝ} (hd : h.degree < n) (hu : 1 ≤ u)
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ 30*u^4 ≤ P.natDegree ∧ P.natDegree ≤ z)
    (hfit : (24*u)*z ≤ min i j) (hL : (((24*u)*z:ℕ):ℝ) ≤ δ/2*n)
    (hi : (i:ℝ) ≤ (1/2-δ)*n) (hj : (j:ℝ) ≤ (1/2-δ)*n)
    (hij : i ≤ j+6*u^4) (hji : j ≤ i+6*u^4)
    (haxis : ∀ d l : ℕ, ∀ b : ℝ, 3*u^2+l ≤ d → (d:ℝ) ≤ (1/2-δ/2)*n →
      CompactBrunAxisShape n h d l ((24*u)*z) b →
      |b / (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 1) :
    |(movingGatedBracket n h (compactBrunPlain j) (compactBrunDown I (24*u) i e) +
      movingGatedBracket n h (compactBrunShort I (24*u) i) (compactBrunDown I (24*u) j e) +
      movingGatedBracket n h (compactBrunUp I (24*u) i e) (compactBrunShort I (24*u) j) +
      movingGatedBracket n h (compactBrunUp I (24*u) j e) (compactBrunDouble I (24*u) i)) /
        (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 4 := by
  by_cases he : (compactBrunTags I (24*u) e).Nonempty
  · obtain ⟨S,hS⟩ := he
    obtain ⟨hy,he'⟩ := compactBrun_tag_degree
      (fun P hp => And.intro (hI P hp).1 (hI P hp).2.2) hS
    have hre : (e:ℝ) ≤ δ/2*n := (Nat.cast_le.mpr he').trans hL
    have hle : i+j+e ≤ n := by
      exact_mod_cast (show (i:ℝ)+j+e ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) e])
    have hI' (P : K[X]) (hp : P ∈ I) :=
      And.intro (hI P hp).1 (And.intro (hI P hp).2.1 (hI P hp).2.2.2)
    obtain ⟨ha,hb,hc,hf⟩ := compact_axis_four_shapes hd hI' he' hle
    have hu' : u^2 ≤ u^4 := Nat.pow_le_pow_right hu (by decide)
    have hne := Nat.cast_nonneg (α:=ℝ) e
    have ha' := haxis _ _ _ (by omega) (by linarith) ha
    have hb' := haxis _ _ _ (by omega) (by linarith) hb
    have hc' := haxis _ _ _ (by omega) (by push_cast; linarith) hc
    have hf' := haxis _ _ _ (by omega) (by push_cast; linarith) hf
    have four (a b c f : ℝ) (A : |a| * (n:ℝ)^6 ≤ 1) (B : |b| * (n:ℝ)^6 ≤ 1)
        (C : |c| * (n:ℝ)^6 ≤ 1) (D : |f| * (n:ℝ)^6 ≤ 1) :
        |a+b+c+f| * (n:ℝ)^6 ≤ 4 := by
      have ht : |a+b+c+f| ≤ |a|+|b|+|c|+|f| := by
        linarith [abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) f]
      exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (n:ℝ)^6)).trans (by linarith)
    rw [add_div,add_div,add_div]
    exact four _ _ _ _ ha' hb' hc' hf'
  · have h0 := not_nonempty_iff_eq_empty.mp he
    simp [movingGatedBracket,compactBrunUp,compactBrunDown,compactBrunRow,compactBrunTagsOn,h0]


set_option maxHeartbeats 4000000 in
private theorem compact_axis_brun_four_row {δ : ℝ}
    (hd : h.degree < n) (hn : 1 ≤ n) (hu : 1 ≤ u)
    (hi0 : n ≤ 10*i) (hj0 : n ≤ 10*j)
    (hsmall : (((24*u)*z:ℕ):ℝ) ≤ (1/10:ℝ)*n)
    (hL : (((24*u)*z:ℕ):ℝ) ≤ δ/2*n)
    (hi : (i:ℝ) ≤ (1/2-δ)*n) (hj : (j:ℝ) ≤ (1/2-δ)*n)
    (hij : i ≤ j+6*u^4) (hji : j ≤ i+6*u^4)
    (haxis : ∀ d l : ℕ, ∀ b : ℝ, 3*u^2+l ≤ d → (d:ℝ) ≤ (1/2-δ/2)*n →
      CompactBrunAxisShape n h d l ((24*u)*z) b →
      |b / (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 1) :
    |compactBrunFourCells (compactBrunBand K (30*u^4) z) (24*u) z n i j h /
      (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 8*n := by
  have h10 : 10*((24*u)*z) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(((24*u)*z:ℕ):ℝ) ≤ n by linarith)
  have hfit : (24*u)*z ≤ min i j := by omega
  rw [compactBrunFourCells,sum_div]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _)
    (by positivity : 0 ≤ (n:ℝ)^6)) ?_
  rw [sum_mul]
  refine le_trans (sum_le_sum (fun e _ => compact_axis_brun_four_cost (e:=e) hd hu
    (fun P hp => mem_compactBrunBand.mp hp) hfit hL hi hj hij hji haxis)) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact_mod_cast (show ((24*u)*z+1)*4 ≤ 8*n by omega)

set_option maxHeartbeats 4000000 in
private theorem compact_axis_brun_sum {S : Finset (ℕ × ℕ)} {ε : ℝ}
    (hS : S ⊆ (range (n+1)) ×ˢ (range (n+1)))
    (hn : 1 ≤ n) (hεn : 32 < ε*(n:ℝ)) (f : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| * (n:ℝ)^6 ≤ 8*n) :
    (n:ℝ)^2 * ∑ p ∈ S, |f p| < ε := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hc : (S.card:ℝ) ≤ 4*(n:ℝ)^2 := by
    have h := card_le_card hS
    rw [card_product,card_range] at h
    have hr : (S.card:ℝ) ≤ ((n:ℝ)+1)*((n:ℝ)+1) := by exact_mod_cast h
    exact hr.trans (by nlinarith)
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ (n:ℝ)^4)
  calc
    _ = (∑ p ∈ S, |f p|) * (n:ℝ)^6 := by ring
    _ ≤ ∑ _ ∈ S, (8:ℝ)*n := by rw [sum_mul]; exact sum_le_sum hf
    _ = (S.card:ℝ)*(8*n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4*(n:ℝ)^2*(8*n) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 32*(n:ℝ)^3 := by ring
    _ < ε*(n:ℝ)*(n:ℝ)^3 := mul_lt_mul_of_pos_right hεn (by positivity)
    _ = ε*(n:ℝ)^4 := by ring


set_option maxHeartbeats 4000000 in
def compactAxisBrunFour (n i j : ℕ) (h : K[X]) : ℝ :=
  let u := Nat.clog 2 n
  compactBrunFourCells (compactBrunBand K (30*u^4) (n/u^3)) (24*u) (n/u^3) n i j h


set_option maxHeartbeats 4000000 in
theorem compact_axis_brun_four_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |compactAxisBrunFour n p.1 p.2 h / (qK K:ℝ)^n|) < ε := by
  obtain ⟨η,hη,N,hN⟩ := compact_axis_long_delta K (by positivity : 0 < δ/2) 2 6
  obtain ⟨b,hb⟩ := exists_nat_gt (32/ε)
  filter_upwards [compactBrun_clog_budget,compact_axis_brun_cost hη,
    compact_axis_brun_cost (by positivity : 0 < δ/2),
    compact_axis_brun_cost (by norm_num : 0 < (1/10:ℝ)),
    eventually_ge_atTop N,eventually_ge_atTop b] with n hn hcost hL hs hn' hnb
  intro h hh hd S hS
  let u := Nat.clog 2 n
  let z := n/u^3
  have hεn : 32 < ε*(n:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hb.trans_le (Nat.cast_le.mpr hnb))
  have haxis (d l : ℕ) (b : ℝ) (hg : 3*u^2+l ≤ d) (hm : (d:ℝ) ≤ (1/2-δ/2)*n)
      (hshape : CompactBrunAxisShape n h d l ((24*u)*z) b) :
      |b / (qK K:ℝ)^n| * (n:ℝ)^6 ≤ 1 := by
    obtain ⟨α,β,L,γ,hα,hβ,hlist,hγ,hb'⟩ := hshape
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,hb']
    exact hN n hn' d l ((24*u)*z) hg hm hcost h hh hd α β L γ hα hβ hlist hγ
  refine compact_axis_brun_sum (hS.trans (filter_subset _ _)) hn.1 hεn _ ?_
  intro p hp
  obtain ⟨hi0,hj0,hi,hj,hij,hji⟩ := (mem_filter.mp (hS hp)).2
  have hu : 1 ≤ u := le_trans (by decide : 1 ≤ 22) hn.2.1
  exact compact_axis_brun_four_row (z:=z) hd hn.1 hu hi0 hj0 (by dsimp only [z,u]; linarith only [hs])
    (by dsimp only [z,u]; linarith only [hL]) hi hj hij hji haxis


set_option maxHeartbeats 4000000 in
theorem compact_axis_thin_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], h ≠ 0 → h.degree < n →
      ∀ S ⊆ compactBrunThinSeam δ n,
        (n:ℝ)^2 * (∑ p ∈ S, |moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n|) < ε := by
  have hε' : 0 < ε/3 := by positivity
  filter_upwards [compactBrunFifth_uniform (K:=K) hδ hε',
    compact_axis_brun_four_uniform (K:=K) hδ hε',
    compactBrunActualCorrection_uniform (K:=K) hε',
    compact_axis_brun_cost (by norm_num : 0 < (1/10:ℝ))] with n h5 h4 h0 hsmall
  intro h hh hd S hS
  have hsub : S ⊆ (range (n+1)) ×ˢ (range (n+1)) := hS.trans (filter_subset _ _)
  have hF := h5 h hh hd S hS
  have hG := h4 h hh hd S hS
  have hC := h0 h hd S hsub
  let u := Nat.clog 2 n
  let z := n/u^3
  let y := 30*u^4
  have h10 : 10*((24*u)*z) ≤ n := by
    exact_mod_cast (show (10:ℝ)*(((24*u)*z:ℕ):ℝ) ≤ n by
      dsimp only [z,u]
      linarith only [hsmall])
  have he (p : ℕ × ℕ) (hp : p ∈ S) :
      moveCofactorCell n h p.1 p.2 = compactBrunFifth n p.1 p.2 u y z h -
        compactAxisBrunFour n p.1 p.2 h + compactBrunActualCorrection n u p.1 p.2 h := by
    obtain ⟨hi,hj,_⟩ := (mem_filter.mp (hS hp)).2
    obtain ⟨hi',hj'⟩ := mem_product.mp (hsub hp)
    exact compactBrun_cell_reindex (u:=u) (y:=y) (z:=z) hd
      (Nat.le_of_lt_succ (mem_range.mp hi')) (Nat.le_of_lt_succ (mem_range.mp hj')) (by omega)
  let qn := (qK K:ℝ)^n
  calc
    _ ≤ (n:ℝ)^2 * ∑ p ∈ S, (|compactBrunFifth n p.1 p.2 u y z h / qn| +
        |compactAxisBrunFour n p.1 p.2 h / qn| +
        |compactBrunActualCorrection n u p.1 p.2 h / qn|) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun p hp => ?_
      rw [he p hp,add_div,sub_div]
      exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ < ε := by
      rw [sum_add_distrib,sum_add_distrib,mul_add,mul_add]
      exact (add_lt_add (add_lt_add hF hG) hC).trans_le (by linarith)


set_option maxHeartbeats 4000000 in
theorem compact_axis_thin_bounded {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ W : ℕ × ℕ → ℝ, (∀ p ∈ S, |W p| ≤ (n:ℝ)^2) →
      |(∑ p ∈ S, W p * moveCofactorCell n h p.1 p.2) /
        ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compact_axis_thin_uniform (K:=K) hδ (by positivity : 0 < ε/9)] with n hn
  intro h hh S hS W hW
  have hb := hn h hh.1 hh.2.1 S hS
  have hl := movingSingular_ge_ninth hh.2.2
  have hp : 0 < movingSingular h := lt_of_lt_of_le (by norm_num) hl
  let A (p : ℕ × ℕ) := moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n
  rw [← div_div,abs_div,abs_of_pos hp,div_lt_iff₀ hp,sum_div]
  calc
    _ ≤ ∑ p ∈ S, |W p * moveCofactorCell n h p.1 p.2 / (qK K:ℝ)^n| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, (n:ℝ)^2 * |A p| := by
      refine sum_le_sum fun p hp' => ?_
      rw [mul_div_assoc,abs_mul]
      exact mul_le_mul_of_nonneg_right (hW p hp') (abs_nonneg _)
    _ = (n:ℝ)^2 * ∑ p ∈ S, |A p| := (mul_sum ..).symm
    _ < ε/9 := hb
    _ ≤ ε * movingSingular h := by nlinarith


set_option maxHeartbeats 4000000 in
theorem compact_axis_thin_smooth_uniform {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : K[X], MovingPrimePower.Admissible n h →
      ∀ S ⊆ compactBrunThinSeam δ n, ∀ x : ℝ,
      |(∑ p ∈ S, s86SmoothDegreeWeight x n p.1 * s86SmoothDegreeWeight x n p.2 *
        moveCofactorCell n h p.1 p.2) / ((qK K:ℝ)^n * movingSingular h)| < ε := by
  filter_upwards [compact_axis_thin_bounded (K:=K) hδ hε] with n hn
  intro h hh S hS x
  refine hn h hh S hS (fun p => s86SmoothDegreeWeight x n p.1 *
    s86SmoothDegreeWeight x n p.2) ?_
  intro p _
  have hw (d : ℕ) : s86SmoothDegreeWeight x n d ≤ n :=
    (s94_smooth_weight_le_half x n d).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [abs_of_nonneg (mul_nonneg (s94_smooth_weight_nonneg x n p.1)
    (s94_smooth_weight_nonneg x n p.2)),sq]
  exact mul_le_mul (hw _) (hw _) (s94_smooth_weight_nonneg x n p.2) (by positivity)

end
end SuperPolyChar2.Part63
end Part63CompactAxisBrunEnd

-- SuperPolyChar2.Part63LowDiagonalPower from Changlong Du, adapted as indicated at the entry.
section Part63LowDiagonalPower
namespace SuperPolyChar2.Part63
open Polynomial Finset Filter GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical Topology BigOperators
noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]


set_option maxHeartbeats 4000000 in
theorem compactLow_cell_power (B : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ h : K[X], h ≠ 0 → h.degree < (n:WithBot ℕ) → ∀ i j : ℕ,
      100*i ≤ 11*n → 100*j ≤ 11*n →
      |moveCofactorCell n h i j / (qK K:ℝ)^n| * (n:ℝ)^B ≤ 1 := by
  let q : ℝ := qK K
  let P := 9+(B+2)*2
  have hq : 1<q := (by norm_num : (1:ℝ)<2).trans_le (qK_cast_ge_two (K:=K))
  have hq0 : 0<q := zero_lt_one.trans hq
  obtain ⟨Cq,hCq,hExact⟩ := compactLow_cell_explicit (K:=K)
  obtain ⟨C,hC,hShort⟩ := compactLow_short_rate_exp (K:=K)
  have hGateE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/4000)
    (show 0 ≤ Cq*64 by positivity) B 4
  have hShortE := compactLow_eventually_poly_exp hq (by norm_num : (0:ℝ)<1/2048000) hC B 5
  have hClog := (compactBrun_clog_div 2).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/24000))
  filter_upwards [eventually_ge_atTop (20000:ℕ),eventually_ge_atTop (2^(2*P+1):ℕ),
    compactBrun_clog_atTop.eventually (eventually_ge_atTop 1),hClog,hGateE,hShortE]
    with n hn hHuge hCl ht hGateE hShortE
  intro h hh hd i j hi hj
  let a := n-i-j
  let b := (Nat.clog 2 n)^2
  let r := if (a+b) % 2=1 then b else b+1
  let N : ℝ := (n:ℝ)+1
  have hN1 : 1 ≤ N := by unfold N; linarith [show (0:ℝ)≤n by positivity]
  have hnb : 24000*b ≤ n := by
    clear * - n b ht hn
    have ht' := (div_lt_iff₀ (by positivity : (0:ℝ)<n)).mp ht
    have hReal : 24000*(Nat.clog 2 n:ℝ)^2 ≤ (n:ℝ) := by linarith
    unfold b
    exact_mod_cast hReal
  have hrParity : (n-i-j+r) % 2=1 := by
    unfold r a
    clear * - n i j b
    split_ifs <;> omega
  have hrb : b ≤ r ∧ r ≤ b+1 := by unfold r; clear * - a b; split_ifs <;> omega
  have hbPos : 0 < b := pow_pos (by exact hCl : 0 < Nat.clog 2 n) 2
  have hr : 0 < r := hbPos.trans_le hrb.1
  have hrn : 500*r ≤ n := by clear * - hrb hnb hn; omega
  have hr' : r ≤ n := by clear * - hrn; omega
  have hPnat : (n+1)^P ≤ qK K^b := compact_axis_clog_square_absorb (two_le_qK (K:=K)) hHuge
  have hob : 8*n ≤ qK K^r := by
    have hN2 : (n+1)^2 ≤ (n+1)^P := Nat.pow_le_pow_right (by positivity) (by unfold P; clear * - B; omega)
    have hN8 : 8*n ≤ (n+1)^2 := by
      have ht : 8 ≤ n+1 := by clear * - hn; omega
      exact (Nat.mul_le_mul_left 8 (Nat.le_succ n)).trans
        (by simpa only [pow_two] using Nat.mul_le_mul_right (n+1) ht)
    exact hN8.trans (hN2.trans (hPnat.trans (Nat.pow_le_pow_right Fintype.card_pos hrb.1)))
  have hQr : N^P ≤ q^r := by
    have ht : (n+1)^P ≤ qK K^r := hPnat.trans (Nat.pow_le_pow_right Fintype.card_pos hrb.1)
    unfold N q
    exact_mod_cast ht
  have hQb : N^(B+2) ≤ q^(b+1) := by
    have hb' : N^P ≤ q^b := by unfold N q; exact_mod_cast hPnat
    exact (pow_le_pow_right₀ hN1 (by unfold P; clear * - B; omega)).trans
      (hb'.trans (pow_le_pow_right₀ hq.le (Nat.le_succ b)))
  have hn₁ : 31 ≤ n := (by decide : 31≤20000).trans hn
  have hii : i ≤ n := by clear * - hi; omega
  have hjj : j ≤ n := by clear * - hj; omega
  have hAxis := compactLow_axis_regular_power hq0 hn₁ hr' hQr
  have hSquare := compactLow_square_regular_power hq0 hn₁ hii hjj hQb
  have hd' : h.natDegree ≤ n := ((natDegree_lt_iff_degree_lt hh).2 hd).le
  have hGE : (Cq*(64*N^4)*q^(-(1/4000:ℝ)*(n:ℝ)))*(n:ℝ)^B ≤ 1/4 := by
    simpa only [mul_assoc] using hGateE
  have hSE := (mul_le_mul_of_nonneg_right (hShort hn hh hd') (by positivity : (0:ℝ) ≤ (n:ℝ)^B)).trans hShortE
  have hbN : 12000*b ≤ n := by clear * - hnb; omega
  have hErr := hExact (r:=r) (b:=b) hn hi hj hr hrn hbN hrParity hob hh hd
  rw [abs_div,abs_of_pos (pow_pos hq0 _)]
  refine (mul_le_mul_of_nonneg_right hErr (by positivity)).trans ?_
  unfold compactLowError
  change (√(65536*N^8*((r:ℝ)+1)/q^r)+_+_+_+_)*(n:ℝ)^B ≤ 1
  simp only [add_mul] at hSquare ⊢
  linarith only [hAxis,hGE,hSE,hSquare]

end
end SuperPolyChar2.Part63
end Part63LowDiagonalPower

-- SuperPolyChar2.Part63CompactAxisActual from Changlong Du, adapted as indicated at the entry.
section Part63CompactAxisActual
namespace SuperPolyChar2.Part63.S94Splice

set_option maxHeartbeats 4000000 in
theorem signedBox_actual (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    SignedBoxActualLimit K :=
  compact_axis_box_glue (compactLow_cell_power (K:=K) 5)
    (fun _ _ hδ hε => compact_axis_thin_smooth_uniform (K:=K) hδ hε)

end SuperPolyChar2.Part63.S94Splice
end Part63CompactAxisActual

-- SuperPolyChar2.Part63S94Closed from Changlong Du, adapted as indicated at the entry.
section Part63S94Closed
namespace SuperPolyChar2.Part63.S94Endpoint

set_option maxHeartbeats 4000000 in
theorem even_moving_pairs_and_density (K : Type*) [Field K] [Fintype K] [CharP K 2] :
    EvenMovingPairs K ∧ EvenMovingTwinLimit K :=
  pairs_and_density_of_signed_box (S94Splice.signedBox_actual K)

end SuperPolyChar2.Part63.S94Endpoint
end Part63S94Closed
