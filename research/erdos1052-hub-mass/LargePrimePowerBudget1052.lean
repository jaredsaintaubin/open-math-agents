import PrimitiveMaximumBudget1052

/-! At a prime exponent l greater than its base plus one, every prime factor
of the full cyclotomic value is primitive. A group of such sources can use
only the prime powers at its actual recipients. -/
namespace PrimitiveSmooth1052
open Polynomial
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (cyclo_order other_index_prime)

theorem primeExponentIdentity {p l : ℕ} (lp:l.Prime) (l2:l≠2) :
    primitiveValue p l*(p+1)=p^l+1 := by
  have no:¬l∣2 := fun d=>l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp d)
  have z:=congrArg (fun F : ℤ[X]=>eval (p:ℤ) F) (cyclotomic_expand_eq_cyclotomic_mul lp no ℤ)
  simp only [expand_eval,eval_mul,cyclotomic_two,eval_add,eval_X,eval_one] at z
  have zz:=congrArg Int.natAbs z.symm
  simpa only [primitiveValue,Int.natAbs_mul,←Nat.cast_pow,←Nat.cast_one (R:=ℤ),
    ←Nat.cast_add,Int.natAbs_natCast] using zz

theorem primeExponentNoIndex {p l r : ℕ} (pp:p.Prime) (lp:l.Prime) (high:p+1<l)
    (rp:r.Prime) (dv:r∣primitiveValue p l) : ¬r∣2*l := by
  intro ix
  have full:=dv.trans (valueDvd pp.one_lt lp.pos)
  rcases rp.dvd_mul.mp ix with a|b
  · obtain rfl: r=2 := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp a
    have no:¬2∣p := fun h=>Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (h.trans (dvd_pow_self p lp.ne_zero))).mp full)
    have l2 : l≠2 := by have:=pp.two_le; omega
    have bad:=other_index_prime Nat.prime_two lp l2 (mul_ne_zero (by decide : (2:ℕ)≠0) lp.ne_zero) no dv (dvd_mul_left l 2)
    exact (Nat.not_lt.mpr lp.two_le) bad
  · obtain rfl: r=l := (Nat.prime_dvd_prime_iff_eq rp lp).mp b
    let : Fact r.Prime := ⟨rp⟩
    have z:((p^r+1:ℕ):ZMod r)=0 := (ZMod.natCast_eq_zero_iff ..).mpr full
    push_cast at z
    have fer : (p:ZMod r)^r=(p:ZMod r) := by simp
    rw [fer] at z
    have small:r∣p+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact z)
    exact (Nat.not_le.mpr high) (Nat.le_of_dvd (Nat.succ_pos p) small)

theorem cleanValueBudget {n : ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆repeatedSources n) (clean:∀p∈P,∀r : ℕ,r.Prime → r∣primitiveValue p (n.factorization p) → ¬r∣2*n.factorization p)
    (closed:∀p∈P,∀r,fullEdge n p r → r∈E) :
    (∏p∈P,primitiveValue p (n.factorization p))∣
      ∏r∈E∩(n.primeFactors.erase 2),r^n.factorization r := by
  classical
  let T:=E∩(n.primeFactors.erase 2)
  let W:=∏p∈P,primitiveValue p (n.factorization p)
  let Z:=∏r∈T,r^n.factorization r
  have dat (p : ℕ) (hp:p∈P):p∈n.primeFactors := (Finset.mem_filter.mp (ps hp)).1
  have ep (p : ℕ) (hp:p∈P):0<n.factorization p :=
    (Nat.prime_of_mem_primeFactors (dat p hp)).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (dat p hp))
  have vp (p : ℕ) (hp:p∈P):0<primitiveValue p (n.factorization p) :=
    valuePos (Nat.prime_of_mem_primeFactors (dat p hp)).one_lt (ep p hp)
  have wpos:0<W := Finset.prod_pos vp
  have zpos:0<Z := Finset.prod_pos (fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors
    (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _)
  change W∣Z
  rw [←Nat.factorization_le_iff_dvd wpos.ne' zpos.ne']
  intro r
  by_cases inT:r∈T
  · have rn:=(Finset.mem_erase.mp (Finset.mem_inter.mp inT).2).2
    have rp:=Nat.prime_of_mem_primeFactors rn
    have r2:=(Finset.mem_erase.mp (Finset.mem_inter.mp inT).2).1
    have w : W.factorization r≤n.factorization r := by
      dsimp only [W]
      rw [Nat.factorization_prod_apply (fun p hp=>(vp p hp).ne'),←Forest1052.oddCapacity hn rp r2]
      apply (Finset.sum_le_sum (g:=fun p=>(p^n.factorization p+1).factorization r) (fun p hp=>?_)).trans
        (Finset.sum_le_sum_of_subset (show P⊆n.primeFactors from fun p hp=>dat p hp))
      exact (Nat.factorization_le_iff_dvd (vp p hp).ne' (Nat.succ_ne_zero _)).mpr
        (valueDvd (Nat.prime_of_mem_primeFactors (dat p hp)).one_lt (ep p hp)) r
    exact w.trans ((rp.pow_dvd_iff_le_factorization zpos.ne').mp (Finset.dvd_prod_of_mem (fun x=>x^n.factorization x) inT))
  · by_cases rp:r.Prime
    · have outside:¬r∣W := by
        intro div
        obtain ⟨p,hp,dv⟩:=(Prime.dvd_finsetProd_iff rp.prime _).mp div
        have pp:=Nat.prime_of_mem_primeFactors (dat p hp)
        have m:=clean p hp r rp dv
        have r2:r≠2 := fun e=>m (e ▸ dvd_mul_right ..)
        have sup:=dv.trans (valueDvd pp.one_lt (ep p hp))
        have fg:=Forest1052.oddCapacity hn rp r2
        have c:=(Finset.single_le_sum (f:=fun a : ℕ=>(a^n.factorization a+1).factorization r) (fun _ _=>Nat.zero_le _) (dat p hp))
        rw [fg] at c
        have pos:=rp.factorization_pos_of_dvd (Nat.succ_ne_zero _) sup
        have rn : r∈n.primeFactors := by
          rw [←Nat.support_factorization,Finsupp.mem_support_iff]
          exact (pos.trans_le c).ne'
        have ord:=cyclo_order rp (mul_ne_zero (by decide : (2:ℕ)≠0) (ep p hp).ne') dv
        rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ rp).mpr (Or.inr m)] at ord
        exact inT (Finset.mem_inter.mpr ⟨closed p hp r ⟨rn,r2,sup,ord⟩,Finset.mem_erase.mpr ⟨r2,rn⟩⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd outside]
      exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ rp]
      exact Nat.zero_le _

theorem primeExponentBudget {n : ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆repeatedSources n) (high:∀p∈P,(n.factorization p).Prime ∧ p+1<n.factorization p)
    (closed:∀p∈P,∀r,fullEdge n p r → r∈E) :
    (∏p∈P,primitiveValue p (n.factorization p))∣
      ∏r∈E∩(n.primeFactors.erase 2),r^n.factorization r := by
  apply cleanValueBudget hn P E ps _ closed
  intro p hp r rp dv
  exact primeExponentNoIndex (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (ps hp)).1)
    (high p hp).1 (high p hp).2 rp dv


theorem frobeniusMiss {p l t k : ℕ} (lp:l.Prime) (high:p^t+1<l) :
    ¬l∣p^(t*l^k)+1 := by
  let : Fact l.Prime:=⟨lp⟩
  have fer (a : ZMod l) (v : ℕ) : a^(l^v)=a := by
    induction v with
    | zero=>simp
    | succ v ih=> simp only [pow_succ l v,pow_mul,ih]; simp
  intro d
  have eq:= (ZMod.natCast_eq_zero_iff ..).mpr d
  change ((p^(t*l^k)+1:ℕ):ZMod l)=0 at eq
  push_cast at eq
  rw [pow_mul,fer] at eq
  have div : l∣p^t+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact eq)
  exact (Nat.not_le.mpr high) (Nat.le_of_dvd (Nat.succ_pos _) div)

theorem primePowerNoIndex {p l k r : ℕ} (pp:p.Prime) (lp:l.Prime) (kp:0<k)
    (high:p+1<l) (rp:r.Prime) (dv:r∣primitiveValue p (l^k)) : ¬r∣2*l^k := by
  intro ix
  have epos:=pow_pos lp.pos k
  have fl : l∣2*l^k := (dvd_pow_self l kp.ne').trans (dvd_mul_left (l^k) 2)
  have h:=dv.trans (valueDvd pp.one_lt epos)
  rcases rp.dvd_mul.mp ix with a|b
  · obtain rfl : r=2 := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp a
    have no : ¬2∣p := fun z=>Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (z.trans (dvd_pow_self _ epos.ne'))).mp h)
    have l2 : l≠2 := by have:=pp.two_le; omega
    have bad:=other_index_prime Nat.prime_two lp l2 (mul_ne_zero (by decide : (2:ℕ)≠0) epos.ne') no dv fl
    exact (Nat.not_lt.mpr lp.two_le) bad
  · obtain rfl:r=l := (Nat.prime_dvd_prime_iff_eq rp lp).mp (rp.dvd_of_dvd_pow b)
    exact (frobeniusMiss (p:=p) (t:=1) (k:=k) rp (by simpa using high)) (by simpa using h)

theorem primePowerBudget {n : ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (P E : Finset ℕ)
    (ps:P⊆repeatedSources n) (high:∀p∈P,∃l k : ℕ,l.Prime ∧ 0<k ∧ p+1<l ∧ n.factorization p=l^k)
    (closed:∀p∈P,∀r,fullEdge n p r → r∈E) :
    (∏p∈P,primitiveValue p (n.factorization p))∣
      ∏r∈E∩(n.primeFactors.erase 2),r^n.factorization r := by
  apply cleanValueBudget hn P E ps _ closed
  intro p hp r rp dv
  obtain ⟨l,k,lp,kp,hi,eq⟩:=high p hp
  rw [eq] at dv ⊢
  exact primePowerNoIndex (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (ps hp)).1) lp kp hi rp dv

#print axioms primeExponentIdentity
#print axioms primeExponentBudget
#print axioms primePowerBudget
end PrimitiveSmooth1052
