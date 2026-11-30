import OddSupplierCapacity1052
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4
import VerifiedBaseTwoBang1052

/-! A simultaneous count of primitive divisors over every prime-power component.
The primitive-divisor inputs are the existing odd-base reduction R2.H1.R3.H1.R4 and
Hankyone's proof of R5.H1 for base two. The index 3 at base two is the exceptional case. -/
namespace Forest1052

def eligibleLevels (p e : ℕ) : Finset ℕ :=
  e.divisors.filter (fun d=>2≤d ∧ Odd (e/d) ∧ (p≠2 ∨ d≠3))

theorem levelWitness {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hd : d∈eligibleLevels p (n.factorization p)) :
    ∃r∈n.primeFactors,r≠2 ∧ r∣p^n.factorization p+1 ∧ orderOf (p:ZMod r)=2*d ∧ 2*d∣r-1 := by
  obtain ⟨dmem,d2,od,ex⟩:=Finset.mem_filter.mp hd
  obtain ⟨de,_⟩:=Nat.mem_divisors.mp dmem
  have pr:=Nat.prime_of_mem_primeFactors hp
  have basic : ∃r : ℕ,r.Prime ∧ r≠2 ∧ r∣p^d+1 ∧ orderOf (p:ZMod r)=2*d := by
    by_cases p2 : p=2
    · subst p
      have dex : d≠3 := ex.resolve_left (not_not_intro rfl)
      by_cases dt : d=2
      · subst d
        refine ⟨5,by decide,by decide,by decide,?_⟩
        have z : orderOf (2 : ZMod 5)=2^(1+1) :=
          orderOf_eq_prime_pow (p:=2) (n:=1) (by decide) (by decide)
        simpa using z
      · obtain ⟨r,rp,ord⟩:=OMA.E1052R5H1.zsigmondy (2*d) (by omega)
        let : Fact r.Prime:=⟨rp⟩
        have dvd:=OMA.E1052R5H1.dvd_two_pow_add_one rp (by omega : 0<d) ord (mul_one d).symm odd_one
        have r2 : r≠2 := by
          rintro rfl
          exact (even_two.pow_of_ne_zero (by omega : d≠0)).add_one.not_two_dvd_nat dvd
        exact ⟨r,rp,r2,dvd,ord⟩
    · exact OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.primitive_odd_shift
        (by have:=pr.two_le; omega) (pr.odd_of_ne_two p2) d2
  obtain ⟨r,rp,r2,dv,ord⟩:=basic
  let : Fact r.Prime:=⟨rp⟩
  have same : d*(n.factorization p/d)=n.factorization p := Nat.mul_div_cancel' de
  have range : p^d+1∣p^n.factorization p+1 := by
    simpa only [one_pow,←pow_mul,same] using od.nat_add_dvd_pow_add_pow (p^d) 1
  have full:=dv.trans range
  have cap:=oddCapacity hn rp r2
  have term : 0<(p^n.factorization p+1).factorization r := rp.factorization_pos_of_dvd (by omega) full
  have le : (p^n.factorization p+1).factorization r ≤ n.factorization r := by
    rw [←cap]
    exact Finset.single_le_sum (f:=fun u : ℕ=>(u^n.factorization u+1).factorization r) (fun _ _=>Nat.zero_le _) hp
  have mem : r∈n.primeFactors := by
    rw [←Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have nz : (p:ZMod r)≠0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact rp.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p (by omega : d≠0)))).mp dv)
  exact ⟨r,mem,r2,full,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nz⟩

def levelTargets (n D L : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r=>2*D∣r-1 ∧ 2*L<r)

def levelsInClass (p e D L : ℕ) : Finset ℕ :=
  (eligibleLevels p e).filter (fun d=>D∣d ∧ L≤d)

theorem sourceLevelCount {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (D L : ℕ) :
    (levelsInClass p (n.factorization p) D L).card ≤
    ((levelTargets n D L).filter (fun r=>r∣p^n.factorization p+1)).card := by
  classical
  let A:=levelsInClass p (n.factorization p) D L
  let T:=(levelTargets n D L).filter (fun r=>r∣p^n.factorization p+1)
  have find (d : ℕ) (hd:d∈A) : ∃r∈T,orderOf (p:ZMod r)=2*d := by
    obtain ⟨dl,div,lo⟩:=Finset.mem_filter.mp hd
    obtain ⟨r,rn,r2,sup,ord,dv⟩:=levelWitness hn hp dl
    have rp:=(Nat.prime_of_mem_primeFactors rn).one_lt
    have size:=Nat.le_of_dvd (by omega : 0<r-1) dv
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨r2,rn⟩,?_,by omega⟩,sup⟩,ord⟩
    exact (Nat.mul_dvd_mul_left 2 div).trans dv
  choose! g gm go using find
  have inj : Set.InjOn g (A:Set ℕ) := by
    intro a ha b hb eq
    have x:=go a ha
    rw [eq,go b hb] at x
    omega
  calc A.card = (A.image g).card := (Finset.card_image_of_injOn inj).symm
       _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr gm)

theorem incomingCapacity {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (r2 : r≠2) (X : Finset ℕ) (xs : X⊆n.primeFactors) :
    (X.filter (fun p=>r∣p^n.factorization p+1)).card ≤ min X.card (n.factorization r) := by
  classical
  refine le_min (Finset.card_filter_le ..) ?_
  let Y:=X.filter (fun p=>r∣p^n.factorization p+1)
  have each (p : ℕ) (hp : p∈Y) : 1≤(p^n.factorization p+1).factorization r :=
    rp.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
  have count:=Finset.sum_le_sum each
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at count
  exact count.trans ((Finset.sum_le_sum_of_subset ((Finset.filter_subset _ X).trans xs)).trans (oddCapacity hn rp r2).le)

theorem allLevelPacking {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (X : Finset ℕ) (xs : X⊆n.primeFactors)
    (D L : ℕ) :
    (∑p∈X,(levelsInClass p (n.factorization p) D L).card) ≤
    ∑r∈levelTargets n D L,min X.card (n.factorization r) := by
  classical
  let T:=levelTargets n D L
  have each (p : ℕ) (hp:p∈X) := sourceLevelCount hn (xs hp) D L
  calc
    _ ≤ ∑p∈X,(T.filter (fun r=>r∣p^n.factorization p+1)).card := Finset.sum_le_sum each
    _ = ∑r∈T,(X.filter (fun p=>r∣p^n.factorization p+1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun r hr=> by
      obtain ⟨rn,_⟩:=Finset.mem_filter.mp hr
      exact incomingCapacity hn (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp rn).2) (Finset.mem_erase.mp rn).1 X xs

#print axioms levelWitness
#print axioms allLevelPacking
end Forest1052