import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! An odd prime whose square does not divide a unitary perfect number can divide at most one of the component successors. This gives a finite exceptional set when sieving simple odd primes in any interval. -/
namespace FinitePath1052
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem uniqueSuccessor {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qp : q.Prime) (q2 : q≠2) (free : ¬q^2∣n)
    (pn : p∈n.primeFactors) (rn : r∈n.primeFactors)
    (pd : q∣p^n.factorization p+1) (rd : q∣r^n.factorization r+1) : p=r := by
  classical
  by_contra ne
  let g (z : ℕ) := z^n.factorization z+1
  have sub : ({p,r}:Finset ℕ)⊆n.primeFactors := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro pn rn
  have divides:=Finset.prod_dvd_prod_of_subset _ _ g sub
  rw [Finset.prod_pair ne] at divides
  have all : (∏z∈n.primeFactors,g z)=2*n := by
    obtain ⟨pos,total⟩:=sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod pos.ne'] at total
    simpa only [g,Nat.add_comm 1] using total
  have sq : q^2∣2*n := by
    rw [pow_two,←all]
    exact (mul_dvd_mul pd rd).trans divides
  exact free ((((Nat.coprime_primes qp Nat.prime_two).mpr q2).pow_left 2).dvd_of_dvd_mul_left sq)

theorem exceptionCount {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P Q : Finset ℕ)
    (ps : P⊆n.primeFactors) (qs : ∀q∈Q,q.Prime ∧ q≠2 ∧ ¬q^2∣n) :
    (P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1)).card ≤ Q.card := by
  classical
  let F (q : ℕ):=P.filter (fun p=>q∣p^n.factorization p+1)
  have single (q : ℕ) (hq : q∈Q) : (F q).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp r hr
    obtain ⟨pp,pd⟩:=Finset.mem_filter.mp hp
    obtain ⟨rp,rd⟩:=Finset.mem_filter.mp hr
    exact uniqueSuccessor hn (qs q hq).1 (qs q hq).2.1 (qs q hq).2.2 (ps pp) (ps rp) pd rd
  have sub : P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1) ⊆ Q.biUnion F := by
    intro p hp
    obtain ⟨pp,q,hq,qd⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨pp,qd⟩⟩
  calc
    _ ≤ (Q.biUnion F).card := Finset.card_le_card sub
    _ ≤ ∑q∈Q,(F q).card := Finset.card_biUnion_le
    _ ≤ ∑_q∈Q,1 := Finset.sum_le_sum single
    _ = _ := by simp

theorem intervalSieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (U Q : Finset ℕ)
    (pr : ∀q∈Q,q.Prime ∧ q≠2) (apart : ∀q∈Q,∀p∈U,q<p) :
    (U.filter (fun p=>p∈n.primeFactors ∧ n.factorization p=1)).card ≤
    Q.card+(U.filter (fun p=>∀q∈Q,¬q∣p ∧ (q^2∣n ∨ ¬q∣p+1))).card := by
  classical
  let P:=U.filter (fun p=>p∈n.primeFactors ∧ n.factorization p=1)
  let R:=Q.filter (fun q=>¬q^2∣n)
  let E:=P.filter (fun p=>∃q∈R,q∣p^n.factorization p+1)
  let V:=U.filter (fun p=>∀q∈Q,¬q∣p ∧ (q^2∣n ∨ ¬q∣p+1))
  have ex : E.card ≤ R.card := exceptionCount hn P R (fun p hp=>(Finset.mem_filter.mp hp).2.1) (by
    intro q hq
    obtain ⟨qq,abs⟩:=Finset.mem_filter.mp hq
    exact ⟨(pr q qq).1,(pr q qq).2,abs⟩)
  have sub : P⊆E∪V := by
    intro p hp
    by_cases exc : p∈E
    · exact Finset.mem_union_left _ exc
    apply Finset.mem_union_right
    obtain ⟨up,pn,pe⟩:=Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨up,?_⟩
    intro q hq
    have prime:=Nat.prime_of_mem_primeFactors pn
    have sep:=apart q hq p up
    refine ⟨fun dv=>(Nat.Prime.eq_one_or_self_of_dvd prime q dv).elim (fun one=>(pr q hq).1.ne_one one) (fun eq=>sep.ne eq),?_⟩
    by_cases rep : q^2∣n
    · exact Or.inl rep
    · refine Or.inr (fun dv=>exc (Finset.mem_filter.mpr ⟨hp,q,Finset.mem_filter.mpr ⟨hq,rep⟩,?_⟩))
      simpa [pe] using dv
  change P.card ≤ Q.card+V.card
  exact ((Finset.card_le_card sub).trans (Finset.card_union_le E V)).trans
    (Nat.add_le_add_right (ex.trans (Finset.card_filter_le ..)) _)

#print axioms intervalSieve
end FinitePath1052