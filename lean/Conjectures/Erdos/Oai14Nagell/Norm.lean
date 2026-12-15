import Conjectures.Erdos.Oai14Nagell.Finite
import Conjectures.Erdos.Oai14Nagell.Sieve
import Conjectures.Erdos.Oai14Nagell.Frame
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.CharP.Lemmas

namespace NagellSieve

set_option maxRecDepth 12000 in
theorem no_5_5 {x y : ℕ} (hx : 1 < x) (lt : x < 16384)
    (eqn : (∑ i ∈ Finset.range 5, x ^ i) = y ^ 5) : False := by
  have e0 := row_at 11 1027 1593 11 (by decide) (by decide) eqn lt (by decide +kernel)
  have e1 := row_at 31 1174405219 1442906487 10 (by decide) (by decide) eqn lt (by decide +kernel)
  have e2 := row_at 41 1378818736651 1242336405057 9 (by decide) (by decide) eqn lt (by decide +kernel)
  have e3 := row_at 61 1154470721324345347 2055761308230576649 9 (by decide) (by decide) eqn lt (by decide +kernel)
  have e4 := row_at 71 1180594192085416935427 1189986270295353786529 8 (by decide) (by decide) eqn lt (by decide +kernel)
  have e5 := row_at 101 1309914647515054879075645670467 1309914691781928710261311030273 8 (by decide) (by decide) eqn lt (by decide +kernel)
  have e6 := row_at 131 1361145207472481878536924095327897387011 1406593625898735159905607753032214513169 7 (by decide) (by decide) eqn lt (by decide +kernel)
  have e7 := row_at 151 2330477215196999814887950329971297982538645783 1432844940042002113567212472136334493037986049 7 (by decide) (by decide) eqn lt (by decide +kernel)
  have e8 := row_at 181 1556470060116154973847123159519763190199979604389265539 1915908529759765840468482421511853916082312105157263361 7 (by decide) (by decide) eqn lt (by decide +kernel)
  exact impossible hx (both e8 (both e7 (both e6 (both e5 (both e4 (both e3 (both e2 (both e1 e0)))))))) (by decide +kernel)

end NagellSieve




namespace NagellFive

private abbrev T := DualNumber (DualNumber (DualNumber (ZMod 5)))

private abbrev dualComm (S : Type) [CommRing S] : CommRing (DualNumber S) := inferInstance

local instance instT : CommRing T := @dualComm _ (@dualComm _ (dualComm (ZMod 5)))

private instance : DecidableEq T := by
  simp only [T, DualNumber, TrivSqZeroExt]
  infer_instance

local instance : Nontrivial T := ⟨⟨0,1,by decide +kernel⟩⟩

private def trial : T := (((1,1),(1,0)),((1,0),(0,0)))

private theorem trial_phi : 1+trial+trial^2+trial^3+trial^4=0 := by decide +kernel

private theorem trial_table :
    ∀ j k x a : Fin 5,
      (x.val:T)-trial=trial^j.val*(1+(trial+trial^4))^k.val*a.val →
      (j.val=1 ∧ k.val=0) ∨ (j.val=3 ∧ k.val=1) := by
  decide +kernel

private theorem scalar {R : Type} [CommRing R] (F : Fifth R) (f : R →+* T)
    (a : R) : ∃ n : Fin 5, (f a)^5=(n.val:T) := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  letI : CharP T 5 := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr (by decide +kernel)
  let g := (frobenius T 5).comp f
  have h : g F.z=1 := by
    change (f F.z)^5=1
    rw [←map_pow,F.fifth,map_one]
  obtain ⟨a,b,c,d,rfl⟩ := F.repr a
  let e := a+b+c+d
  let u : Fin 5 := ⟨(e % 5).toNat, by omega⟩
  refine ⟨u,?_⟩
  have hu : (u.val:T) = (e:T) := by
    rw [CharP.intCast_eq_intCast_mod T 5 (a:=e)]
    have i : (u.val:ℤ)= e % 5 := by dsimp [u]; omega
    simpa only [Int.cast_natCast,Nat.cast_ofNat] using congrArg (fun v:ℤ => (v:T)) i
  rw [hu]
  change g ((a:R)+(b:R)*F.z+(c:R)*F.z^2+(d:R)*F.z^3) = _
  simp only [map_add,map_mul,map_pow,map_intCast,h,one_pow,mul_one]
  simp only [e,Int.cast_add]

namespace Fifth

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] (F : Fifth R)

theorem fifth_reduce [IsPrincipalIdealRing R] {x y : ℕ} (hy : ¬5∣y)
    (eqn : 1+x+x^2+x^3+x^4=y^5) :
    ∃ a:R, (x:R)-F.z= -F.z*a^5 ∨ (x:R)-F.z= -(1+F.z)*a^5 := by
  obtain ⟨j,k,hj,hk,a,e⟩ := F.extract_fifth hy eqn
  obtain ⟨f,hf⟩ := F.lift trial trial_phi
  obtain ⟨n,hn⟩ := scalar F f a
  have g := congrArg f e
  simp only [t,map_sub,map_natCast,map_mul,map_pow,map_add,map_one,hf,hn] at g
  letI : CharP T 5 := (CharP.charP_iff_prime_eq_zero Nat.prime_five).mpr (by decide +kernel)
  rw [CharP.natCast_eq_natCast_mod T 5 x] at g
  have split : (j=1 ∧ k=0) ∨ (j=3 ∧ k=1) :=
    trial_table ⟨j,hj⟩ ⟨k,hk⟩ ⟨x % 5,Nat.mod_lt _ (by decide)⟩ n g
  rcases split with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨-a, .inl ?_⟩
    rw [e]
    ring
  · refine ⟨a,.inr ?_⟩
    rw [e,t]
    linear_combination (F.z^3-F.z^2+1)*a^5*F.phi

end Fifth
end NagellFive
