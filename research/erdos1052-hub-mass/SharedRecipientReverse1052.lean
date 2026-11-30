import LargePrimePowerBudget1052
import Mathlib.NumberTheory.Multiplicity

/-! Reverse constraints on prime bases feeding a common primitive divisor. -/
namespace SharedRecipient1052
open PrimitiveSmooth1052

theorem reverseProduct {p l : ℕ} (pp:p.Prime) (lp:l.Prime) (odd:l≠2) :
    (primitiveValue p l-1)*(p+1)=p*(p^(l-1)-1) := by
  have iden:=primeExponentIdentity (p:=p) lp odd
  have pos:=valuePos pp.one_lt lp.pos
  have pw : 0<p^(l-1) := pow_pos pp.pos _
  have eq : p^l=p*p^(l-1) := by
    nth_rw 1 [show l=(l-1)+1 by have:=lp.pos; omega]
    rw [pow_succ,mul_comm]
  rw [eq] at iden
  have a : primitiveValue p l-1+1=primitiveValue p l := by omega
  have b : p^(l-1)-1+1=p^(l-1) := by omega
  nlinarith only [iden,congrArg (fun x : ℕ=>x*(p+1)) a,congrArg (fun x : ℕ=>p*x) b]

theorem reverseOnce {p l : ℕ} (pp:p.Prime) (lp:l.Prime) (odd:l≠2) :
    (primitiveValue p l-1).factorization p=1 := by
  have eq:=reverseProduct pp lp odd
  have ep : l-1≠0 := by have:=lp.one_lt; omega
  have lower:=Nat.one_lt_pow ep pp.one_lt
  have wpos : 0<primitiveValue p l-1 := by
    by_contra! bad
    have z:primitiveValue p l-1=0 := by omega
    rw [z,zero_mul] at eq
    exact (Nat.mul_pos pp.pos (by omega : 0<p^(l-1)-1)).ne' eq.symm
  have nd : ¬p∣p^(l-1)-1 := by
    intro h
    have all:=Nat.dvd_sub (dvd_pow_self p ep) h
    have dif : p^(l-1)-(p^(l-1)-1)=1 := by omega
    exact pp.not_dvd_one (dif ▸ all)
  have notPlus : ¬p∣p+1 := fun h=>pp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp h)
  have fac:=congrArg (fun t : ℕ=>t.factorization p) eq
  change ((primitiveValue p l-1)*(p+1)).factorization p=(p*(p^(l-1)-1)).factorization p at fac
  rw [Nat.factorization_mul wpos.ne' (Nat.succ_ne_zero _),Nat.factorization_mul pp.ne_zero (by omega : p^(l-1)-1≠0),
    Finsupp.add_apply,Finsupp.add_apply,pp.factorization_self,Nat.factorization_eq_zero_of_not_dvd nd,
    Nat.factorization_eq_zero_of_not_dvd notPlus,add_zero,add_zero] at fac
  exact fac

#print axioms reverseOnce
end SharedRecipient1052