import SmallThreePowerFacts1052
import FablePrivate1052

/-! Exchange the forced simple primes at exponent seven for the ones at exponent five.
The binary exponent is preserved. -/
namespace Erdos1052.SinglePowerWindow
set_option maxRecDepth 8192
open Finset FablePrefixGap1052
open FablePrivate1052 (usigma usigma_mul isUnitaryPerfect_of_usigma usigma_of_isUnitaryPerfect)

private def oldBlock : ℕ := 3^7*23*137*547
private def newBlock : ℕ := 3^5*31*61

private theorem oldFac (q : ℕ) : oldBlock.factorization q =
    (if 3=q then 7 else 0)+(if 23=q then 1 else 0)+
    (if 137=q then 1 else 0)+(if 547=q then 1 else 0) := by
  simp (disch := decide) only [oldBlock,Nat.factorization_mul, Finsupp.add_apply,
    Nat.prime_three.factorization_pow,(by decide : Nat.Prime 23).factorization,
    (by decide : Nat.Prime 137).factorization,(by decide : Nat.Prime 547).factorization,
    Finsupp.single_apply]

private theorem newFac (q : ℕ) : newBlock.factorization q =
    (if 3=q then 5 else 0)+(if 31=q then 1 else 0)+(if 61=q then 1 else 0) := by
  simp (disch := decide) only [newBlock,Nat.factorization_mul, Finsupp.add_apply,
    Nat.prime_three.factorization_pow,(by decide : Nat.Prime 31).factorization,
    (by decide : Nat.Prime 61).factorization,Finsupp.single_apply]

private theorem forcedSimple {n r e p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : OnlyPower n r e) (pp : p.Prime) (odd : p≠2) (other : p≠r) (dvd : p∣2*n) :
    p∈simples n := by
  have mem := odd_prime_mem hn pp odd dvd
  refine mem_simples.mpr ⟨mem,odd,?_⟩
  by_contra ne
  have rep := mem_repeats.mpr ⟨mem,odd,ne⟩
  exact other (mem_singleton.mp (core.1 ▸ rep))

private theorem copOfZero {q m : ℕ} (pp : q.Prime) (nz : m≠0) (val : m.factorization q=0) :
    Nat.Coprime q m := pp.coprime_iff_not_dvd.mpr (fun dvd=>by
  have pos := pp.factorization_pos_of_dvd nz dvd
  omega)

private theorem ratioEquality : usigma oldBlock * newBlock = usigma newBlock * oldBlock := by
  simp (disch := decide) only [oldBlock,newBlock,usigma_mul]
  have a : usigma (3^7)=2188 := by decide +kernel
  have b : usigma (3^5)=244 := by decide +kernel
  rw [a,b,(by decide +kernel : usigma 23=24),(by decide +kernel : usigma 137=138),
    (by decide +kernel : usigma 547=548),(by decide +kernel : usigma 31=32),
    (by decide +kernel : usigma 61=62)]
  decide

theorem transferSeven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (core : OnlyPower n 3 7)
    (absent : ¬31∣n) :
    ∃ k, Erdos1052.IsUnitaryPerfect k ∧ OnlyPower k 3 5 ∧ k.factorization 2=n.factorization 2 := by
  have s547 := seedSimple hn core (by decide : Nat.Prime 547) (by decide) (by decide) (by decide)
  have s137 := forcedSimple hn core (by decide : Nat.Prime 137) (by decide) (by decide)
    ((by decide : 137∣547+1).trans (simple_succ_dvd hn s547))
  have s23 := forcedSimple hn core (by decide : Nat.Prime 23) (by decide) (by decide)
    ((by decide : 23∣137+1).trans (simple_succ_dvd hn s137))
  have v23 := (mem_simples.mp s23).2.2
  have v137 := (mem_simples.mp s137).2.2
  have v547 := (mem_simples.mp s547).2.2
  have dv : oldBlock∣n := by
    apply (Nat.factorization_le_iff_dvd (by decide : oldBlock≠0) hn.2.ne').mp
    intro q
    rw [oldFac]
    by_cases h₁ : 3=q
    · subst q; simp [core.2]
    by_cases h₂ : 23=q
    · subst q; simp [v23]
    by_cases h₃ : 137=q
    · subst q; simp [v137]
    by_cases h₄ : 547=q
    · subst q; simp [v547]
    simp [h₁,h₂,h₃,h₄]
  obtain ⟨m,hm⟩ := dv
  have mp : 0 < m := by
    by_contra! hz
    have : m=0 := by omega
    simp [this] at hm
    exact hn.2.ne' hm
  have org (q : ℕ) : n.factorization q=oldBlock.factorization q+m.factorization q := by
    rw [hm,Nat.factorization_mul (by decide : oldBlock≠0) mp.ne',Finsupp.add_apply]
  have zero (q : ℕ) (eq : n.factorization q=oldBlock.factorization q) : m.factorization q=0 := by
    have := org q
    omega
  have z3 := zero 3 (by simp [core.2,oldFac])
  have co3 := copOfZero Nat.prime_three mp.ne' z3
  have co23 := copOfZero (by decide : Nat.Prime 23) mp.ne' (zero 23 (by simp [oldFac,v23]))
  have co137 := copOfZero (by decide : Nat.Prime 137) mp.ne' (zero 137 (by simp [oldFac,v137]))
  have co547 := copOfZero (by decide : Nat.Prime 547) mp.ne' (zero 547 (by simp [oldFac,v547]))
  have oc : Nat.Coprime oldBlock m := (((co3.pow_left 7).mul_left co23).mul_left co137).mul_left co547
  have md : m∣n := ⟨oldBlock,hm.trans (Nat.mul_comm _ _)⟩
  have a61 : ¬61∣n := by
    intro dvd
    have s := forcedSimple hn core (by decide : Nat.Prime 61) (by decide) (by decide)
      (dvd.trans (dvd_mul_left n 2))
    exact absent (Nat.dvd_of_mem_primeFactors (odd_prime_mem hn (by decide : Nat.Prime 31)
      (by decide) ((by decide : 31∣61+1).trans (simple_succ_dvd hn s))))
  have c31 := (by decide : Nat.Prime 31).coprime_iff_not_dvd.mpr (fun h=>absent (h.trans md))
  have c61 := (by decide : Nat.Prime 61).coprime_iff_not_dvd.mpr (fun h=>a61 (h.trans md))
  have nc : Nat.Coprime newBlock m := ((co3.pow_left 5).mul_left c31).mul_left c61
  let k := newBlock*m
  have kp : 0<k := Nat.mul_pos (by decide) mp
  have ku : Erdos1052.IsUnitaryPerfect k := by
    apply isUnitaryPerfect_of_usigma kp
    change usigma (newBlock*m)=2*(newBlock*m)
    rw [usigma_mul nc]
    have w := usigma_of_isUnitaryPerfect hn
    rw [hm,usigma_mul oc] at w
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<oldBlock)
    calc
      oldBlock*(usigma newBlock*usigma m) = (usigma newBlock*oldBlock)*usigma m := by ring
      _ = (usigma oldBlock*newBlock)*usigma m := by rw [ratioEquality]
      _ = newBlock*(usigma oldBlock*usigma m) := by ring
      _ = oldBlock*(2*(newBlock*m)) := by rw [w]; ring
  have fac (q : ℕ) : k.factorization q=newBlock.factorization q+m.factorization q := by
    dsimp only [k]
    rw [Nat.factorization_mul (by decide : newBlock≠0) mp.ne',Finsupp.add_apply]
  have k3 : k.factorization 3=5 := by simp [fac,newFac,z3]
  refine ⟨k,ku,⟨?_,k3⟩,by simp [fac,org,newFac,oldFac]⟩
  ext q
  constructor
  · intro rep
    obtain ⟨pf,odd,ne⟩ := mem_repeats.mp rep
    by_contra off
    have h3 : 3≠q := fun e=>off (by simp [e])
    have z31 := Nat.factorization_eq_zero_of_not_dvd (fun h=>absent (h.trans md))
    have z61 := Nat.factorization_eq_zero_of_not_dvd (fun h=>a61 (h.trans md))
    have h31 : 31≠q := by rintro rfl; exact ne (by simp [fac,newFac,z31])
    have h61 : 61≠q := by rintro rfl; exact ne (by simp [fac,newFac,z61])
    have same : k.factorization q=m.factorization q := by simp [fac,newFac,h3,h31,h61]
    obtain ⟨pp,dq,_⟩ := Nat.mem_primeFactors.mp pf
    have pos := pp.factorization_pos_of_dvd kp.ne' dq
    have ng : 2≤n.factorization q := by have := org q; omega
    have nq := Nat.mem_primeFactors.mpr ⟨pp,Nat.dvd_of_factorization_pos (by omega : n.factorization q≠0),hn.2.ne'⟩
    exact off (core.1 ▸ (mem_repeats.mpr ⟨nq,odd,by omega⟩))
  · intro h
    obtain rfl := mem_singleton.mp h
    have pf : 3∈k.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,k3]; decide
    exact mem_repeats.mpr ⟨pf,by decide,by omega⟩

#print axioms transferSeven
end Erdos1052.SinglePowerWindow
