import CyclotomicCompression1052

/-! Compress to an index bounded by the radical itself. Only its largest
prime factor can be an imprimitive factor of the evaluated polynomial. -/
namespace PrimitiveSmooth1052
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (other_index_prime double_cyclo_dvd)

def radicalHeight (N : ℕ) := max 4 (∏q∈N.primeFactors,q)

theorem compressAllowed (Q : Finset ℕ) (pos : ∀q∈Q,1≤q) (N : ℕ) (hi : 3≤N) (smooth : N.primeFactors⊆Q) :
    ∃j k : ℕ,3≤j ∧ j≤ (max 4 (∏q∈Q,q)) ∧ 0<k ∧
      ∀x : ℤ,eval x (cyclotomic N ℤ)=eval (x^k) (cyclotomic j ℤ) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases low : N≤ (max 4 (∏q∈Q,q))
    · exact ⟨N,1,hi,low,by decide,fun _=>by simp⟩
    have big : 4<N := lt_of_le_of_lt (le_max_left ..) (lt_of_not_ge low)
    have nonsq : ¬Squarefree N := by
      intro sq
      apply low
      apply le_trans _ (le_max_right ..)
      rw [←Nat.prod_primeFactors_of_squarefree sq]
      exact Finset.prod_le_prod_of_subset_of_one_le smooth (fun _ _=>Nat.zero_le _)
        (fun q hq _=>pos q hq)
    rw [Nat.squarefree_iff_prime_squarefree] at nonsq
    push Not at nonsq
    obtain ⟨q,qp,div⟩:=nonsq
    obtain ⟨t,ht⟩:=div
    let u:=q*t
    have ut : u*q=N := by dsimp [u]; rw [ht]; ring
    have up : 0<u := by
      have pos : 0<u*q := by rw [ut]; omega
      by_contra! bad
      have zero : u=0 := by omega
      simp only [zero,zero_mul,lt_self_iff_false] at pos
    have ul : u<N := ut ▸ lt_mul_of_one_lt_right up qp.one_lt
    have ug : 3≤u := by
      have qd : q∣u := dvd_mul_right q t
      have qu := Nat.le_of_dvd up qd
      by_contra! h
      have q2 : q=2 := by have := qp.two_le; omega
      have u2 : u=2 := by omega
      rw [q2,u2] at ut
      omega
    have un : u∣N := ut ▸ dvd_mul_right u q
    obtain ⟨j,k,j0,jmax,k0,eq⟩:=ih u ul ug ((Nat.primeFactors_mono un (by omega)).trans smooth)
    refine ⟨j,q*k,j0,jmax,Nat.mul_pos qp.pos k0,?_⟩
    intro x
    rw [←ut,←cyclotomic_expand_eq_cyclotomic qp (show q∣u from dvd_mul_right q t) ℤ,
      expand_eval,eq (x^q),←pow_mul]


theorem radicalCompression (N : ℕ) (hn : 3≤N) :
    ∃j k : ℕ,3≤j ∧ j≤ radicalHeight N ∧ 0<k ∧
      ∀x : ℤ,eval x (cyclotomic N ℤ)=eval (x^k) (cyclotomic j ℤ) :=
  compressAllowed N.primeFactors (fun _ hp=>(Nat.prime_of_mem_primeFactors hp).one_lt.le)
    N hn (Finset.Subset.refl _)

theorem oneExceptional {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp:p∈n.primeFactors)
    (many : 2≤n.factorization p) (E : Finset ℕ)
    (targets : ∀r∈n.primeFactors,r≠2 → r∣p^n.factorization p+1 →
      orderOf (p:ZMod r)=2*n.factorization p → r∈E) :
    ∃l : ℕ,l≤ radicalHeight (2*n.factorization p) ∧
      (eval (p:ℤ) (cyclotomic (2*n.factorization p) ℤ)).natAbs.primeFactors⊆insert l E := by
  classical
  let N:=2*n.factorization p
  have N0 : N≠0 := by dsimp [N]; omega
  have two : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,N0⟩
  obtain ⟨l,lm,maxi⟩:=N.primeFactors.exists_max_image id ⟨2,two⟩
  have prodpos : 0<∏q∈N.primeFactors,q := Finset.prod_pos (fun q h=>(Nat.prime_of_mem_primeFactors h).pos)
  have size : l≤ radicalHeight N := (Nat.le_of_dvd prodpos (Finset.dvd_prod_of_mem id lm)).trans (le_max_right ..)
  refine ⟨l,size,?_⟩
  intro r hr
  rcases Finset.mem_union.mp (indexedSupport hn hp many E targets hr) with inside|imprim
  · exact Finset.mem_insert_of_mem inside
  by_cases same : r=l
  · exact Finset.mem_insert.mpr (Or.inl same)
  have rp:=Nat.prime_of_mem_primeFactors hr
  have rd:=Nat.dvd_of_mem_primeFactors hr
  have dvd : r∣p^n.factorization p+1 := rd.trans (double_cyclo_dvd (by omega) (Nat.prime_of_mem_primeFactors hp).one_lt)
  have no : ¬r∣p := fun h=>rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p (by omega : n.factorization p≠0)))).mp dvd)
  have lt:=other_index_prime rp (Nat.prime_of_mem_primeFactors lm) (Ne.symm same) N0 no rd (Nat.dvd_of_mem_primeFactors lm)
  exact False.elim (Nat.not_lt_of_ge (maxi r imprim) lt)

#print axioms radicalCompression
#print axioms oneExceptional
end PrimitiveSmooth1052