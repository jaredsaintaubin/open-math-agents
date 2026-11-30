import RepeatedHubLimit1052

/-! Parity of the binary supply forces a second supplier at a repeated
prime in the exceptional chain through 5 and 3. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham

theorem oddValuationModThree (N : ℕ) (res : N%3=2) :
    ∃r∈N.primeFactors,r%3=2 ∧ Odd (N.factorization r) := by
  by_contra! no
  have ne : N≠0 := by omega
  have point (r : ℕ) (hr : r∈N.primeFactors) : r^(N.factorization r) ≡ 1 [MOD 3] := by
    have dv := Nat.dvd_of_mem_primeFactors hr
    have nz : r%3≠0 := fun h=>by have := (Nat.dvd_of_mod_eq_zero h).trans dv; omega
    by_cases two : r%3=2
    · obtain ⟨k,hk⟩ := (Nat.not_odd_iff_even.mp (no r hr two))
      have eq : r^2 ≡ 1 [MOD 3] := by
        change (r^2)%3=1
        rw [Nat.pow_mod,two]
      simpa [hk,←two_mul,pow_mul] using eq.pow k
    · have eq : r ≡ 1 [MOD 3] := by change r%3=1; omega
      simpa using eq.pow (N.factorization r)
  have q := Nat.ModEq.prod_one point
  rw [show (∏x∈N.primeFactors,x^N.factorization x)=N from Nat.prod_factorization_pow_eq_self ne] at q
  change N%3=1 at q
  omega

theorem mixedSupplierOfChain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<n.factorization 2) (mod4 : 4∣n.factorization 2)
    (three : 3∈simples n) (five : 5∈simples n) :
    ∃r∈repeats n,r%3=2 ∧ Odd ((2^n.factorization 2+1).factorization r) ∧
      Even (n.factorization r) ∧ ∃s∈n.primeFactors,s≠2 ∧ s≠r ∧
        Odd ((s^n.factorization s+1).factorization r) := by
  classical
  let a := n.factorization 2
  let B := 2^a+1
  obtain ⟨k,hk⟩ := mod4
  have B3 : B%3=2 := by
    dsimp [B,a]
    rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨r,rb,r3,odd⟩ := oddValuationModThree B B3
  have pr := Nat.prime_of_mem_primeFactors rb
  have div := Nat.dvd_of_mem_primeFactors rb
  have h2m : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have Bdiv : B∣2*n := by simpa only [B,a,Nat.add_comm] using succ_dvd hn h2m
  have r2 : r≠2 := by
    rintro rfl
    have e : 2∣2^a := dvd_pow_self _ ha.ne'
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right e).mp div)
  have rn := odd_prime_mem hn pr r2 (div.trans Bdiv)
  have r5 : r≠5 := by
    rintro rfl
    apply not_dvd_fourth_5 (2^k)
    change 5∣2^(n.factorization 2)+1 at div
    rwa [hk,mul_comm 4 k,pow_mul] at div
  have even : Even (n.factorization r) := by
    by_contra deny
    obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp deny
    have neg : r^2 ≡ 1 [MOD 3] := by
      change (r^2)%3=1
      rw [Nat.pow_mod,r3]
    have rem := (neg.pow t).mul (Nat.ModEq.refl r (n:=3))
    simp only [one_pow,one_mul,←pow_mul,←pow_succ] at rem
    have rr : (r^(n.factorization r))%3=2 := by
      rw [ht]
      change _ % 3 = r % 3 at rem
      exact rem.trans r3
    have hit : 3∣1+r^n.factorization r := by omega
    have fiveHit : 3∣1+5^n.factorization 5 := by rw [(mem_simples.mp five).2.2]; decide
    exact r5 (unique_supplier hn three rn (mem_simples.mp five).1 hit fiveHit)
  have er := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rn)
  have rep : r∈repeats n := mem_repeats.mpr ⟨rn,r2,by obtain ⟨t,ht⟩ := even; omega⟩
  refine ⟨r,rep,r3,odd,even,?_⟩
  let g := fun s : ℕ=>(s^n.factorization s+1).factorization r
  have val := FableSieveTail1052.oddCapacity hn pr r2
  change (∑s∈n.primeFactors,g s)=_ at val
  have split := sum_erase_add n.primeFactors g h2m
  have go : Odd (g 2) := odd
  have rem : Odd (∑s∈n.primeFactors.erase 2,g s) := by
    rw [Nat.odd_iff] at go ⊢
    have := Nat.even_iff.mp even
    omega
  by_contra! none
  have all : ∀s∈n.primeFactors.erase 2,Even (g s) := by
    intro s hs
    obtain ⟨s2,sm⟩ := mem_erase.mp hs
    by_cases eq : s=r
    · subst s
      have rd : r∣r^n.factorization r := dvd_pow_self _ er.ne'
      have nd : ¬r∣r^n.factorization r+1 := fun hit=>pr.not_dvd_one ((Nat.dvd_add_right rd).mp hit)
      simp [g,Nat.factorization_eq_zero_of_not_dvd nd]
    · exact Nat.not_odd_iff_even.mp (none s sm s2 eq)
  exact (Nat.not_odd_iff_even.mpr (Finset.even_sum g all)) rem

#print axioms mixedSupplierOfChain
end Erdos1052.RepeatedMassSieve
