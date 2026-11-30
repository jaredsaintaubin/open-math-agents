import MixedIndexRecipients1052

/-! An elementary bound on the totient removes any density assumption from the mixed-index estimate. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052

private theorem products (S : Finset ℕ) (two : ∀p∈S,2≤p) :
    (∏p∈S,p) ≤ (S.card+1)*(∏p∈S,(p-1)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S gt ih =>
    have ps := two p (Finset.mem_insert_self ..)
    have no : p∉S := fun hp=>(lt_irrefl p) (gt p hp)
    have base := ih (fun x hx=>two x (Finset.mem_insert_of_mem hx))
    have sub : S⊆Finset.Ico 2 p := fun x hx=>
      Finset.mem_Ico.mpr ⟨two x (Finset.mem_insert_of_mem hx),gt x hx⟩
    have count := Finset.card_le_card sub
    rw [Nat.card_Ico] at count
    have e : p-1+1=p := by omega
    have step : p*(S.card+1) ≤ (S.card+1+1)*(p-1) := by
      rw [←e] at count ⊢
      simp only [Nat.add_sub_cancel] at count ⊢
      nlinarith only [show S.card+1≤p-1 by omega]
    rw [Finset.card_insert_of_notMem no,Finset.prod_insert no,Finset.prod_insert no]
    exact (Nat.mul_le_mul_left p base).trans (by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏x∈S,(x-1)) step)

theorem totientLoss {m : ℕ} (mp : 0 < m) : m≤(Nat.log 2 m+1)*m.totient := by
  let S := m.primeFactors
  have prime (q : ℕ) (hq : q∈S) := Nat.prime_of_mem_primeFactors hq
  have rad := Nat.le_of_dvd mp (Nat.prod_primeFactors_dvd m)
  have a := Finset.prod_le_prod' (s:=S) (f:=fun _=>2) (g:=id) (fun q hq=>(prime q hq).two_le)
  rw [Finset.prod_const] at a
  have low : 2^S.card ≤ m := a.trans rad
  have count := Nat.le_log_of_pow_le (by decide : 1<2) low
  have fact := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  rw [Nat.totient_eq_div_primeFactors_mul]
  calc
    m = (m/(∏q∈S,q))*(∏q∈S,q) := fact.symm
    _ ≤ (m/(∏q∈S,q))*((S.card+1)*(∏q∈S,(q-1))) :=
      Nat.mul_le_mul_left _ (products S (fun q hq=>(prime q hq).two_le))
    _ ≤ _ := by
      change _ ≤ (Nat.log 2 m+1)*((m/(∏q∈S,q))*(∏q∈S,(q-1)))
      rw [Nat.mul_left_comm (Nat.log 2 m+1)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right count 1))

theorem rankAtHeight {n J D U : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (dp : 0<D)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E) (limit : ∀p∈P,n.factorization p ≤ U)
    (scale : ∀p∈P,∀q∈P,p^(n.factorization p) ≤ (q^(n.factorization q))^D)
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(2*((8*(Nat.log 2 (2*U)+1)*J)*D)+1)^2 ≤
      (n.factorization p).gcd (n.factorization q)) : P.card≤E.card := by
  apply mixedRank hn dp P E mem cap closed _ scale shared
  intro p hp
  have pn := (Finset.mem_filter.mp (mem hp)).1
  have ep := (Nat.prime_of_mem_primeFactors pn).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
  have low := totientLoss (by omega : 0<2*n.factorization p)
  have lu := Nat.log_mono_right (b:=2) (Nat.mul_le_mul_left 2 (limit p hp))
  exact (show n.factorization p≤2*n.factorization p by omega).trans
    (low.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right lu 1)))

#print axioms totientLoss
#print axioms rankAtHeight
end Erdos1052.MixedBox