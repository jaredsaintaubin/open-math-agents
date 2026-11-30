import FreeUpper1052

/-! All new simple primes between X and 2X come from products of free
prime factors at X and a uniquely determined power of two. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052

def nextValue (X m : ℕ) := 2^(((X+1)/m).log2+1)*m-1

def newValues (X : ℕ) (S : List ℕ) :=
  (subsetValues (possibleFree S S) X).map (nextValue X)

theorem gapIndex {X k m p : ℕ} (mp : 0 < m) (kp : 0<k) (lo : X<p) (hi : p≤2*X)
    (eq : 2^k*m=p+1) : nextValue X m=p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  have half : 2^j*m≤X := by rw [pow_succ] at eq; nlinarith only [hi,eq]
  have lv : 2^j≤(X+1)/m := (Nat.le_div_iff_mul_le mp).mpr (by omega)
  have uv : (X+1)/m<2^(j+1) := (Nat.div_lt_iff_lt_mul mp).mpr (by
    calc
      X+1 < p+1 := Nat.succ_lt_succ lo
      _ = 2^(j+1)*m := eq.symm
      _ = _ := by ac_rfl)
  have nz : (X+1)/m≠0 := by have := pow_pos (by decide : 0<2) j; omega
  have id : Nat.log 2 ((X+1)/m)=j :=
    (Nat.log_eq_iff (Or.inr ⟨by decide,nz⟩)).mpr ⟨lv,uv⟩
  unfold nextValue
  rw [←Nat.log2_eq_log_two] at id
  rw [id,eq]
  omega

theorem newValues_complete {n X : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : List ℕ} (hs : S.toFinset=windowHead n X) (high : ∀r∈repeats n,X<r)
    {p : ℕ} (sp : p∈simples n) (lo : X<p) (hi : p≤2*X) : p∈newValues X S := by
  let V := p+1
  let k := V.factorization 2
  let T := V.primeFactors.erase 2
  let m := ∏q∈T,q
  have pp := simple_prime sp
  have pd := simple_succ_dvd hn sp
  have vz : V≠0 := by dsimp [V]; omega
  have aux (q : ℕ) (hq : q∈T) : q∈simples n ∧ q∈possibleFree S S := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
    have size := two_mul_le qp odd pp.1 pp.2 qd
    have qb : q≤X := by omega
    have qm := odd_prime_mem hn qp odd (qd.trans pd)
    have ss : q∈simples n := by
      refine mem_simples.mpr ⟨qm,odd,?_⟩
      by_contra ne
      exact (not_lt_of_ge qb) (high q (mem_repeats.mpr ⟨qm,odd,ne⟩))
    have sm : q∈S := List.mem_toFinset.mp (hs ▸ (show q∈windowHead n X from mem_filter.mpr ⟨ss,qb⟩))
    refine ⟨ss,List.mem_filter.mpr ⟨sm,List.all_eq_true.mpr ?_⟩⟩
    intro u hu
    have uh : u∈windowHead n X := hs ▸ List.mem_toFinset.mpr hu
    obtain ⟨us,ule⟩ := mem_filter.mp uh
    apply decide_eq_true
    intro dv
    have eq := simple_parent_unique hn ss sp us qd dv
    omega
  have val (q : ℕ) (hq : q∈T) : V.factorization q=1 := by
    have qf := Nat.mem_primeFactors.mp (mem_of_mem_erase hq)
    have vpos := (Nat.Prime.factorization_pos_of_dvd qf.1 vz qf.2.1)
    have vcap := (Nat.factorization_le_iff_dvd vz (mul_ne_zero (by decide : (2:ℕ)≠0) hn.2.ne')).mpr pd q
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply] at vcap
    have odd := ne_of_mem_erase hq
    rw [Nat.factorization_eq_zero_of_not_dvd (fun d=>odd ((Nat.prime_dvd_prime_iff_eq qf.1 Nat.prime_two).mp d)),
      (mem_simples.mp (aux q hq).1).2.2] at vcap
    omega
  have two : 2∈V.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,vz⟩
    rcases pp.1.eq_two_or_odd with eq|od
    · exact (pp.2 eq).elim
    · dsimp [V]; omega
  have eq : 2^k*m=p+1 := by
    have h := mul_prod_erase V.primeFactors (fun q=>q^V.factorization q) two
    apply Eq.trans _ (h.trans (Nat.prod_primeFactors_pow_factorization vz).symm)
    congr 1
    exact prod_congr rfl (fun r hr=>by rw [val r hr,pow_one])
  have mp : 0 < m := prod_pos (fun q hq=>(simple_prime (aux q hq).1).1.pos)
  have kp : 0<k := Nat.Prime.factorization_pos_of_dvd Nat.prime_two vz (Nat.mem_primeFactors.mp two).2.1
  have pow : 2≤2^k := (Nat.pow_le_pow_right (by decide : 0<2) kp)
  have mb : m≤X := by nlinarith only [eq,hi,pow,mp]
  have vals := subsetValues_complete (fun q hq=>(aux q hq).2)
    (fun q hq=>(simple_prime (aux q hq).1).1.pos) mb
  exact List.mem_map.mpr ⟨m,vals,gapIndex mp kp lo hi eq⟩

#print axioms newValues_complete
end Erdos1052.RepeatedMassSieve

