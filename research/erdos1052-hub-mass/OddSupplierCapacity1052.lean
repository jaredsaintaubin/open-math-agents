import ForestSources1052

/-! Every occurrence of an odd prime in the successors of the prime-power components uses a unit of its valuation in n. This bounds the number of exceptions to an interval sieve with arbitrary repeated primes. -/
namespace Forest1052
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem oddCapacity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime) (q2 : q≠2) :
    (∑p∈n.primeFactors,(p^n.factorization p+1).factorization q)=n.factorization q := by
  let a (p : ℕ):=p^n.factorization p+1
  obtain ⟨nz,prod⟩:=sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod nz.ne'] at prod
  have eq : (∏p∈n.primeFactors,a p)=2*n := by simpa only [a,Nat.add_comm 1] using prod
  have notdvd : ¬q∣2 := fun h=>q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
  change (∑p∈n.primeFactors,(a p).factorization q)=_
  rw [←Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors)=>by dsimp [a]; omega),eq,
    Nat.factorization_mul (by decide) nz.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd notdvd,zero_add]

theorem multiplicityExceptions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P Q : Finset ℕ)
    (ps : P⊆n.primeFactors) (qs : ∀q∈Q,q.Prime ∧ q≠2) :
    (P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1)).card ≤ ∑q∈Q,n.factorization q := by
  classical
  let F (q : ℕ):=P.filter (fun p=>q∣p^n.factorization p+1)
  have count (q : ℕ) (hq : q∈Q) : (F q).card≤n.factorization q := by
    have pos (p : ℕ) (hp : p∈F q) : 1≤(p^n.factorization p+1).factorization q :=
      (qs q hq).1.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    have s:=Finset.sum_le_sum pos
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at s
    rw [←oddCapacity hn (qs q hq).1 (qs q hq).2]
    exact s.trans (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans ps) (fun _ _ _=>Nat.zero_le _))
  have sub : P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1) ⊆ Q.biUnion F := by
    intro p hp
    obtain ⟨pp,q,hq,d⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨pp,d⟩⟩
  exact ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum count)

theorem siftSimplePrimes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P Q : Finset ℕ)
    (ps : P⊆simples n) (qs : ∀q∈Q,q.Prime ∧ q≠2) :
    P.card ≤ (∑q∈Q,n.factorization q) + (P.filter (fun p=>∀q∈Q,¬q∣p+1)).card := by
  classical
  let R:=P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1)
  have bound:=multiplicityExceptions hn P Q (ps.trans (Finset.filter_subset _ _)) qs
  let W:=P.filter (fun p=>∀q∈Q,¬q∣p+1)
  have inc : P\R⊆W := by
    intro p hp
    obtain ⟨pp,nr⟩:=Finset.mem_sdiff.mp hp
    have one:=(simpleData (ps pp)).2.2.2.1
    refine Finset.mem_filter.mpr ⟨pp,?_⟩
    intro q hq dv
    exact nr (Finset.mem_filter.mpr ⟨pp,q,hq,by simpa [one] using dv⟩)
  have c:=Finset.card_sdiff_add_card_eq_card (show R⊆P from Finset.filter_subset _ _)
  have cc:=Finset.card_le_card inc
  change R.card≤_ at bound
  change P.card≤_+W.card
  omega

#print axioms oddCapacity
#print axioms siftSimplePrimes
end Forest1052