import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenHyperbolaOrder
import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenTerminalGeometry
open Filter Finset
open scoped Classical
namespace ChenMoving

private theorem mass_nonneg (X t L U K r : ℕ) (b : ℕ → ℂ) :
    0 ≤ smallPairMass X t L U K r (fun ψ m=>b m*ψ m) := by
  unfold smallPairMass; positivity

private theorem split_conductors (Q R:ℕ) (f:ℕ→ℝ) (hf:∀r,0≤f r) :
    (∑r∈Icc 1 Q,f r) ≤ (∑r∈Icc 1 R,f r) + ∑r∈Ioc R Q,f r := by
  have subset : Icc 1 Q ⊆ (Icc 1 R) ∪ (Ioc R Q) := by
    intro r hr
    have hh := mem_Icc.mp hr
    by_cases h:r≤R
    · exact mem_union_left _ (mem_Icc.mpr ⟨hh.1,h⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨lt_of_not_ge h,hh.2⟩)
  have disj : Disjoint (Icc 1 R) (Ioc R Q) := by
    apply disjoint_left.mpr; intro r h₁ h₂
    exact (mem_Ioc.mp h₂).1.not_ge (mem_Icc.mp h₁).2
  rw [←sum_union disj]
  exact sum_le_sum_of_subset_of_nonneg subset fun i _ _ => hf i

theorem merged_character_block (a : ℝ) (ha : 0 < a)
    (small : ∀ {A B η V : ℝ}, 0<A → 0≤B → 0<η → 0<V →
      ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, ∀ (t L U K R:ℕ), 1≤t → t≤X → L≤U →
        (X:ℝ)^η≤(U:ℝ) → (K:ℝ)*(U:ℝ)≤V*(X:ℝ) → (R:ℝ)≤(Real.log (X:ℝ))^B →
        ∀ G:(r:ℕ)→DirichletCharacter ℂ r→ℕ→ℂ,
          (∀ r ψ m,m∈Icc 1 K → ‖G r ψ m‖≤1) →
          ∑ r∈Icc 1 R,smallPairMass X t L U K r (G r) ≤ C*(X:ℝ)*(Real.log (X:ℝ))^(-A)) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ X:ℕ in atTop, ∀ t Q L U j p : ℕ,
      1≤t → t≤X → Q≤X → (Q:ℝ) ≤ ((X:ℝ)^(1/2:ℝ))/(Real.log (X:ℝ))^(a+2) →
      p ∈ Ico ⌈(X:ℝ)^(1/10:ℝ)⌉₊ ⌈(X:ℝ)^(1/3:ℝ)⌉₊ → 2^j≤p → p<2*2^j →
      p≤U → L≤U → U≤2*2^j → Ioc L U ⊆ Ioc (2^j-1) (2^j-1+2^j) →
      ∀ b:ℕ→ℂ, (∀m, ‖b m‖≤1) →
      ∑r∈Icc 1 Q,smallPairMass X t L U (2^terminalLevel X (2^j)) r (fun θ m=>b m*θ m) ≤
        C*(X:ℝ)*(Real.log (X:ℝ))^(-a) := by
  obtain ⟨C,hC,sm⟩ := small ha (show 0≤a+3 by linarith)
    (by norm_num : (0:ℝ)<1/10) (by norm_num : (0:ℝ)<4)
  refine ⟨C+512,by linarith,?_⟩
  have loglim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sm,occupied_terminal_block (a+2),loglim.eventually_ge_atTop 3,
    eventually_ge_atTop (1:ℕ)] with X hsm geo hlog hx
  intro t Q L U j p ht htX hQ Qcut hp hplo hphi hpu hLU hU2 hspan b hb
  let ℓ := Real.log (X:ℝ)
  let τ := ℓ^(-(a+2))
  let R := ⌈2*ℓ^(a+2)⌉₊
  let P := 2^j
  let k := terminalLevel X P
  let K := 2^k
  let W (r:ℕ) := smallPairMass X t L U K r (fun θ m=>b m*θ m)
  change 3 ≤ ℓ at hlog
  have lp : 0<ℓ := by linarith
  have l1 : 1≤ℓ := by linarith
  have inv : τ = (ℓ^(a+2))⁻¹ := Real.rpow_neg lp.le _
  have uni : 1 ≤ ℓ^(a+2) := Real.one_le_rpow l1 (by linarith)
  have RC : (R:ℝ) ≤ ℓ^(a+3) := by
    have z := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 2*ℓ^(a+2))
    change (R:ℝ) < 2*ℓ^(a+2)+1 at z
    rw [show a+3=(a+2)+1 by ring,Real.rpow_add_one lp.ne']
    nlinarith only [z,uni,mul_nonneg (sub_nonneg.mpr hlog) (Real.rpow_nonneg lp.le (a+2))]
  have RR : 2≤τ*(R:ℝ) := by
    rw [inv,inv_mul_eq_div,le_div_iff₀ (Real.rpow_pos_of_pos lp _)]
    exact Nat.le_ceil _
  have QQ : (Q:ℝ) ≤ τ*Real.sqrt (2*(X:ℝ)) := by
    apply Qcut.trans
    rw [←Real.sqrt_eq_rpow,div_eq_inv_mul,←inv]
    gcongr
    linarith [Nat.cast_nonneg (α:=ℝ) X]
  obtain ⟨_,vol,bal1,bal2,kcost,_⟩ := geo j p hp hplo hphi
  have v : (P:ℝ)*(K:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast vol
  have ku : (K:ℝ)*(U:ℝ) ≤ 4*(X:ℝ) := by
    have hi : (U:ℝ) ≤ 2*(P:ℝ) := by exact_mod_cast hU2
    nlinarith only [v,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg K)]
  have ux : (X:ℝ)^(1/10:ℝ) ≤ U :=
    (Nat.ceil_le.mp (mem_Ico.mp hp).1).trans (by exact_mod_cast hpu)
  let G (r:ℕ) (θ:DirichletCharacter ℂ r) (m:ℕ) := b m * θ m
  have gb : ∀r θ m,m∈Icc 1 K → ‖G r θ m‖≤1 := by
    intro r θ m _
    simpa [G] using (mul_le_mul (hb m) (θ.norm_le_one (m:ZMod r)) (norm_nonneg _) zero_le_one)
  have low := hsm t L U K R ht htX hLU ux ku RC G gb
  change (∑r∈Icc 1 R,W r) ≤ C*X*ℓ^(-a) at low
  have high := hyperbola_large_pair_mass X t Q R P (P-1) L U K k b (by exact Nat.pow_pos (by decide : 0 < 2))
    hspan le_rfl (fun m _=>hb m) (by positivity : 0≤2*(X:ℝ)) (Real.rpow_pos_of_pos lp _)
    v RR bal1 bal2 QQ
  have qcost : (Nat.log 2 Q+1:ℕ) ≤ (2*ℓ+2:ℝ) := by
    have h : (Nat.log 2 Q:ℝ) ≤ (Nat.log 2 X:ℝ) := by exact_mod_cast Nat.log_mono_right hQ
    push_cast
    linarith [nat_log_two_growth X hx]
  have hτ : 0≤τ := Real.rpow_nonneg lp.le _
  have x0 : (0:ℝ)≤X := Nat.cast_nonneg _
  change ((k:ℝ)+1) ≤ 2*ℓ+2 at kcost
  have cost : ((k:ℝ)+1)*((Nat.log 2 Q+1:ℕ):ℝ) ≤ (4*ℓ)*(4*ℓ) :=
    mul_le_mul (kcost.trans (by linarith)) (qcost.trans (by linarith)) (Nat.cast_nonneg _) (by positivity)
  have expid : ℓ*ℓ*τ=ℓ^(-a) := by
    change ℓ*ℓ*ℓ^(-(a+2))=_
    rw [←sq,←Real.rpow_two,←Real.rpow_add lp]
    congr 1; ring
  have cap : (∑r∈Ioc R Q,W r) ≤ 512*(X:ℝ)*ℓ^(-a) := by
    apply high.trans
    change ((k:ℝ)+1)*((Nat.log 2 Q+1:ℕ):ℝ)*(16*τ*(2*(X:ℝ))) ≤ _
    apply (mul_le_mul_of_nonneg_right cost (by positivity)).trans_eq
    rw [←expid]; ring
  exact (split_conductors Q R W (fun r=>mass_nonneg ..)).trans
    ((add_le_add low cap).trans_eq (by ring))

end ChenMoving
