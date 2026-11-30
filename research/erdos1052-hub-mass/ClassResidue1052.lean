import Mathlib

/-! A prime `ℓ ≡ 1 (mod 2^(t+1))` has a residue `ρ` with `ρ^(2^t) ≡ -1 (mod ℓ)`. -/
namespace Erdos1052.TwoAdic

theorem exists_root {t ℓ : ℕ} (pr : ℓ.Prime) (cls : (ℓ:ZMod (2^(t+1)))=1) :
    ∃ρ : ℕ,0<ρ ∧ ρ<ℓ ∧ ℓ∣ρ^(2^t)+1 := by
  haveI : Fact ℓ.Prime := ⟨pr⟩
  have dv : 2^(t+1)∣ℓ-1 := by
    have h : ((ℓ-1:ℕ):ZMod (2^(t+1)))=0 := by
      rw [Nat.cast_sub pr.one_le,cls]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod ℓ)ˣ)
  have ord : orderOf g=ℓ-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
      Nat.totient_prime pr]
  obtain ⟨d,hd⟩ := dv
  have dpos : 0<d := by
    rcases d.eq_zero_or_pos with rfl | h
    · have := pr.two_le
      omega
    · exact h
  let h := g^d
  have top : h^(2^(t+1))=1 := by
    rw [←pow_mul,Nat.mul_comm,←hd,←ord]
    exact pow_orderOf_eq_one g
  have mid : h^(2^t)≠1 := by
    rw [←pow_mul]
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [ord,hd,pow_succ]
    have : 0<2^t := by positivity
    nlinarith
  let x : ZMod ℓ := ((h^(2^t) : (ZMod ℓ)ˣ) : ZMod ℓ)
  have sq : x^2=1 := by
    have : (h^(2^t))^2=(1:(ZMod ℓ)ˣ) := by rw [←pow_mul,←pow_succ]; exact top
    have cast := congrArg (fun u : (ZMod ℓ)ˣ=>(u:ZMod ℓ)) this
    simpa [x] using cast
  have ne : x≠1 := by
    intro eq
    apply mid
    exact Units.ext (by simpa [x] using eq)
  have neg : x= -1 := by
    rcases sq_eq_one_iff.mp sq with h1 | h1
    · exact absurd h1 ne
    · exact h1
  let ρ := ((h:(ZMod ℓ)ˣ):ZMod ℓ).val
  have cast : (ρ:ZMod ℓ)=((h:(ZMod ℓ)ˣ):ZMod ℓ) := ZMod.natCast_zmod_val _
  refine ⟨ρ,?_,ZMod.val_lt _,?_⟩
  · apply Nat.pos_of_ne_zero
    intro zero
    have : ((h:(ZMod ℓ)ˣ):ZMod ℓ)=0 := (ZMod.val_eq_zero _).mp zero
    exact Units.ne_zero h this
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [cast]
    have : ((h:(ZMod ℓ)ˣ):ZMod ℓ)^(2^t)=x := by simp [x]
    rw [this,neg]
    ring

/-- A fixed residue `ρ` with `ρ^(2^t) ≡ -1 (mod ℓ)`, or 0 if there is none. -/
noncomputable def root (t ℓ : ℕ) : ℕ := by
  classical
  exact if h : ∃ρ : ℕ,0<ρ ∧ ρ<ℓ ∧ ℓ∣ρ^(2^t)+1 then Classical.choose h else 0

theorem root_spec {t ℓ : ℕ} (pr : ℓ.Prime) (cls : (ℓ:ZMod (2^(t+1)))=1) :
    0<root t ℓ ∧ root t ℓ<ℓ ∧ ℓ∣(root t ℓ)^(2^t)+1 := by
  classical
  have h := exists_root pr cls
  unfold root
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- A prime of the class is odd. -/
theorem class_odd {t ℓ : ℕ} (cls : (ℓ:ZMod (2^(t+1)))=1) : ℓ%2=1 := by
  have h : (ℓ:ZMod (2^(t+1)))=((1:ℕ):ZMod (2^(t+1))) := by rw [cls]; simp
  have m := (ZMod.natCast_eq_natCast_iff' ℓ 1 (2^(t+1))).mp h
  have two : 2∣2^(t+1) := dvd_pow_self 2 (by omega)
  have big : 1<2^(t+1) := Nat.one_lt_two_pow (by omega)
  rw [Nat.mod_eq_of_lt big] at m
  rw [←Nat.mod_mod_of_dvd ℓ two,m]

/-- If `q` has the residue `root t ℓ` modulo `ℓ`, then `ℓ` divides `q^(2^t) + 1`. -/
theorem root_hit {t ℓ q : ℕ} (spec : ℓ∣(root t ℓ)^(2^t)+1) (hit : q%ℓ=root t ℓ) :
    ℓ∣q^(2^t)+1 := by
  have cong : q^(2^t)+1≡(q%ℓ)^(2^t)+1 [MOD ℓ] :=
    ((Nat.mod_modEq q ℓ).symm.pow _).add_right 1
  rw [hit] at cong
  exact (Nat.modEq_zero_iff_dvd.mp (cong.trans (Nat.modEq_zero_iff_dvd.mpr spec)))

/-- If the exponent `e` has 2-adic valuation `t`, then `q^(2^t) + 1` divides `q^e + 1`. -/
theorem type_dvd (q : ℕ) {e t : ℕ} (e0 : e≠0) (v : padicValNat 2 e=t) : q^(2^t)+1∣q^e+1 := by
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd e0
  have mk : padicValNat 2 (2^k*m)=k := by
    have m0 : m≠0 := by
      rintro rfl
      simp at e0
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [padicValNat.mul (by positivity) m0,padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd odd.not_two_dvd_nat,add_zero]
  rw [mk] at v
  subst v
  have h := odd.nat_add_dvd_pow_add_pow (x:=q^(2^k)) (y:=1)
  simpa only [one_pow,←pow_mul] using h

#print axioms exists_root
#print axioms type_dvd
end Erdos1052.TwoAdic
