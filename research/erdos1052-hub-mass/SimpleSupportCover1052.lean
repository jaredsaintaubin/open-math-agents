import SimpleWindowProduct1052

/-! Enumerate the possible primes of exponent one in a bounded interval
by multiplying the odd prime divisors of their successors. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052

def subsetValues : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | q::qs, b => subsetValues qs b ++
      (if q≤b then (subsetValues qs (b/q)).map (q*·) else [])

theorem subsetValues_complete {qs : List ℕ} {S : Finset ℕ}
    (sub : ∀q∈S,q∈qs) (pos : ∀q∈S,0<q) {b : ℕ} (le : (∏q∈S,q)≤b) :
    (∏q∈S,q)∈subsetValues qs b := by
  induction qs generalizing S b with
  | nil =>
    have eq : S=∅ := eq_empty_iff_forall_notMem.mpr (fun q h=>List.not_mem_nil (sub q h))
    simp [eq,subsetValues]
  | cons q qs ih =>
    by_cases mem : q∈S
    · let T := S.erase q
      have pr : q*(∏r∈T,r)=(∏r∈S,r) := mul_prod_erase _ (fun r : ℕ=>r) mem
      have qp := pos q mem
      have tp : 0<(∏r∈T,r) := prod_pos (fun r hr=>pos r (mem_of_mem_erase hr))
      have qb : q≤b := by nlinarith only [le,pr,tp,qp]
      have tb : (∏r∈T,r)≤b/q := (Nat.le_div_iff_mul_le qp).mpr (by simpa [mul_comm] using pr.le.trans le)
      have sub' (r : ℕ) (hr : r∈T) : r∈qs :=
        (List.mem_cons.mp (sub r (mem_of_mem_erase hr))).resolve_left (ne_of_mem_erase hr)
      have hi := ih sub' (fun r hr=>pos r (mem_of_mem_erase hr)) tb
      simp only [subsetValues,if_pos qb,List.mem_append,List.mem_map]
      exact Or.inr ⟨_,hi,pr⟩
    · have sub' (r : ℕ) (hr : r∈S) : r∈qs :=
        (List.mem_cons.mp (sub r hr)).resolve_left (fun eq=>mem (eq ▸ hr))
      exact List.mem_append_left _ (ih sub' pos le)

def extensions (qs : List ℕ) (X k : ℕ) : List ℕ :=
  (List.range (k+1)).flatMap (fun i=>
    (subsetValues (qs.filter (fun q=>q != 3 && q != 5)) ((X+1)/2^i)).map (fun v=>2^i*v-1))

def Covers (n X : ℕ) (qs : List ℕ) := ∀p∈simples n,p≤X → p∈qs

theorem coverStepWith {n B X k u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3∈simples n) (h5 : 5∈simples n) (hu : u∈simples n) (u5 : 5∣u+1)
    (hi : ∀r∈repeats n,B<r) (dbl : X≤2*B) (cut : X+1<2^(k+1))
    (qs ds : List ℕ) (prev : Covers n B qs)
    (special : ∀p : ℕ,p=5 ∨ p=u → p≤X → p∈ds)
    (good : (extensions qs X k).all (fun p=>decide (p≤X → p.Prime → p∈ds))=true) :
    Covers n X ds := by
  intro p sp px
  by_cases ps : p=5 ∨ p=u
  · exact special _ ps px
  have pp := simple_prime sp
  have pd := simple_succ_dvd hn sp
  let V := p+1
  let e := V.factorization 2
  let T := V.primeFactors.erase 2
  have vz : V≠0 := by dsimp [V]; omega
  have aux (q : ℕ) (hq : q∈T) : q∈simples n ∧ q≤B ∧ q≠3 ∧ q≠5 := by
    obtain ⟨odd,mem⟩ := mem_erase.mp hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp mem
    have bnd := two_mul_le qp odd pp.1 pp.2 qd
    have qb : q≤B := by omega
    have qm := odd_prime_mem hn qp odd (qd.trans pd)
    have ss : q∈simples n := by
      refine mem_simples.mpr ⟨qm,odd,?_⟩
      by_contra ne
      exact (not_lt_of_ge qb) (hi q (mem_repeats.mpr ⟨qm,odd,ne⟩))
    refine ⟨ss,qb,?_,?_⟩
    · rintro rfl
      exact ps (Or.inl (simple_parent_unique hn h3 sp h5 qd (by decide)))
    · rintro rfl
      exact ps (Or.inr (simple_parent_unique hn h5 sp hu qd u5))
  have val (q : ℕ) (hq : q∈T) : V.factorization q=1 := by
    have qf := Nat.mem_primeFactors.mp (mem_of_mem_erase hq)
    have vpos := (Nat.Prime.factorization_pos_of_dvd qf.1 vz qf.2.1)
    have vcap := (Nat.factorization_le_iff_dvd vz (mul_ne_zero (by decide : (2:ℕ)≠0) hn.2.ne')).mpr pd q
    rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply] at vcap
    have odd := ne_of_mem_erase hq
    rw [Nat.factorization_eq_zero_of_not_dvd (fun d=>odd ((Nat.prime_dvd_prime_iff_eq qf.1 Nat.prime_two).mp d)),(mem_simples.mp (aux q hq).1).2.2] at vcap
    omega
  have two : 2∈V.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,vz⟩
    rcases pp.1.eq_two_or_odd with eq|od
    · exact (pp.2 eq).elim
    · dsimp [V]; omega
  have decomp : 2^e*(∏q∈T,q)=V := by
    have h := mul_prod_erase V.primeFactors (fun q=>q^V.factorization q) two
    apply Eq.trans _ (h.trans (Nat.prod_primeFactors_pow_factorization vz).symm)
    congr 1
    exact prod_congr rfl (fun r hr=>by rw [val r hr,pow_one])
  have tpos : 0<(∏q∈T,q) := prod_pos (fun q hq=>(simple_prime (aux q hq).1).1.pos)
  have ep : 2^e≤V := by nlinarith only [decomp,tpos,pow_pos (by decide : 0<2) e]
  have ek : e<k+1 := by
    by_contra! ge
    have := Nat.pow_le_pow_right (by decide : 0<2) ge
    dsimp only [V] at ep
    omega
  have tb : (∏q∈T,q)≤(X+1)/2^e := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [mul_comm,decomp]; dsimp [V]; omega)
  have choices := subsetValues_complete (qs:=qs.filter (fun q=>q != 3 && q != 5))
    (S:=T) (fun q hq=>by
      obtain ⟨hs,hb,n3,n5⟩ := aux q hq
      exact List.mem_filter.mpr ⟨prev q hs hb,by simp [n3,n5]⟩)
    (fun q hq=>(simple_prime (aux q hq).1).1.pos) tb
  have ext : p∈extensions qs X k := List.mem_flatMap.mpr ⟨e,List.mem_range.mpr ek,
    List.mem_map.mpr ⟨_,choices,by rw [decomp]; simp [V]⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp good p ext) px pp.1

theorem coverStep {n B X k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3∈simples n) (h5 : 5∈simples n) (h79 : 79∈simples n)
    (hi : ∀r∈repeats n,B<r) (dbl : X≤2*B) (cut : X+1<2^(k+1))
    (qs ds : List ℕ) (prev : Covers n B qs)
    (special : ∀p : ℕ,p=5 ∨ p=79 → p≤X → p∈ds)
    (good : (extensions qs X k).all (fun p=>decide (p≤X → p.Prime → p∈ds))=true) :
    Covers n X ds :=
  coverStepWith hn h3 h5 h79 (by decide) hi dbl cut qs ds prev special good

#print axioms coverStepWith
#print axioms coverStep
end Erdos1052.RepeatedMassSieve

