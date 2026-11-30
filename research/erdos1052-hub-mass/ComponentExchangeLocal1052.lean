import ComponentExchangeTree1052

/-! Recognize a reversible component exchange directly from the factorization
of a single unitary perfect number. -/
namespace Erdos1052.ComponentExchange
open FablePrivate1052 (usigma usigma_mul)

private theorem sigmaPower {p e : ℕ} (pp : p.Prime) (ep : 0<e) :
    usigma (p^e)=p^e+1 := by
  rw [usigma,Nat.primeFactors_prime_pow ep.ne' pp,Finset.prod_singleton,Nat.factorization_pow_self pp]

private theorem mulRatio {a z Q : ℕ} (zp : 0<z) (bal : (z-1)*Q=a*z+1) :
    (a+1)*(a*z*Q)=((a*z+1)*(Q+1))*a := by
  have restore : z-1+1=z := by omega
  have rel : z*Q=a*z+1+Q := by conv_lhs => rw [←restore,add_mul,one_mul,bal]
  nlinarith only [congrArg (fun t=>a*t) rel]

theorem preserves {x y : ℕ} (s : Step x y) :
    Erdos1052.IsUnitaryPerfect x ↔ Erdos1052.IsUnitaryPerfect y := by
  obtain ⟨xp,pp,qp,diff,odd,used,fresh,dp,hp,balance⟩ := s
  rename_i p q d h
  let a := x.factorization p
  have div : p^a∣x := (pp.pow_dvd_iff_le_factorization xp.ne').mpr le_rfl
  obtain ⟨m,split⟩ := div
  have mp : 0 < m := by
    by_contra! small
    have : m=0 := by omega
    simp_all
  have fp : m.factorization p=0 := by
    have e : x.factorization p=(p^a).factorization p+m.factorization p := by
      rw [split,Nat.factorization_mul (pow_pos pp.pos _).ne' mp.ne',Finsupp.add_apply]
    rw [Nat.factorization_pow_self pp] at e
    change a=a+m.factorization p at e
    omega
  have pm : p.Coprime m := pp.coprime_iff_not_dvd.mpr (fun dvd=>by
    have := pp.factorization_pos_of_dvd mp.ne' dvd
    omega)
  have qm : q.Coprime m := qp.coprime_iff_not_dvd.mpr (fun dvd=>fresh (dvd.trans ⟨p^a,split.trans (Nat.mul_comm _ _)⟩))
  have pq := (Nat.coprime_primes pp qp).mpr diff
  have old : (p^a).Coprime m := pm.pow_left a
  have new : (p^(a+d)*q^h).Coprime m := (pm.pow_left _).mul_left (qm.pow_left _)
  have ratio : usigma (p^a)*(p^(a+d)*q^h)=usigma (p^(a+d)*q^h)*p^a := by
    rw [usigma_mul ((pq.pow_left _).pow_right _),sigmaPower pp used,sigmaPower pp (by omega),sigmaPower qp hp,pow_add]
    apply mulRatio (pow_pos pp.pos _)
    simpa [a,pow_add] using balance
  have eqY : x*p^d*q^h=(p^(a+d)*q^h)*m := by
    conv_lhs => rw [split]
    rw [pow_add]
    ring
  rw [eqY]
  constructor
  · intro orig
    exact BlockExchange.swap (pow_pos pp.pos a) (Nat.mul_pos (pow_pos pp.pos _) (pow_pos qp.pos _))
      mp old new ratio (split ▸ orig)
  · intro image
    have orig := BlockExchange.swap (Nat.mul_pos (pow_pos pp.pos _) (pow_pos qp.pos _)) (pow_pos pp.pos a)
      mp new old ratio.symm image
    rwa [←split] at orig

def Removable (n : ℕ) : Prop := ∃p q d : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ q≠2 ∧
  0<d ∧ d<n.factorization p ∧ 0<n.factorization q ∧
  (p^d-1)*q^(n.factorization q)=p^(n.factorization p)+1

private theorem findPredecessor {n : ℕ} (np : 0<n) (rem : Removable n) : ∃x,Step x n := by
  obtain ⟨p,q,d,pp,qp,diff,odd,dp,lt,pos,eq⟩ := rem
  let h := n.factorization q
  have gcd := (Nat.coprime_primes pp qp).mpr diff
  have a : p^d∣n := (pp.pow_dvd_iff_le_factorization np.ne').mpr lt.le
  have b : q^h∣n := (qp.pow_dvd_iff_le_factorization np.ne').mpr le_rfl
  have both := ((gcd.pow_left d).pow_right h).mul_dvd_of_dvd_of_dvd a b
  obtain ⟨x,split⟩ := both
  have xp : 0<x := by
    by_contra! small
    have : x=0 := by omega
    simp_all
  have nx : n=x*p^d*q^h := by
    conv_lhs => rw [split]
    ring
  have val (r : ℕ) : n.factorization r=x.factorization r+(if p=r then d else 0)+(if q=r then h else 0) := by
    conv_lhs =>
      rw [nx,Nat.factorization_mul (Nat.mul_pos xp (pow_pos pp.pos _)).ne' (pow_pos qp.pos _).ne',
        Nat.factorization_mul xp.ne' (pow_pos pp.pos _).ne',Finsupp.add_apply,Finsupp.add_apply,
        pp.factorization_pow,qp.factorization_pow,Finsupp.single_apply,Finsupp.single_apply]
  have vp : n.factorization p=x.factorization p+d := by simpa [Ne.symm diff] using val p
  have vq : h=x.factorization q+h := by simpa [h,diff] using val q
  have fresh : ¬q∣x := fun div=>by
    have := qp.factorization_pos_of_dvd xp.ne' div
    omega
  have ex : (p^d-1)*q^h=p^(x.factorization p+d)+1 := by rw [←vp]; exact eq
  exact ⟨x,nx ▸ Step.grow xp pp qp diff odd (by omega) fresh dp pos ex⟩

private theorem removableOfStep {x y : ℕ} (s : Step x y) : Removable y := by
  obtain ⟨xp,pp,qp,diff,odd,used,fresh,dp,hp,balance⟩ := s
  rename_i p q d h
  have val (r : ℕ) : (x*p^d*q^h).factorization r=x.factorization r+(if p=r then d else 0)+(if q=r then h else 0) := by
    simp only [Nat.factorization_mul (Nat.mul_pos xp (pow_pos pp.pos _)).ne' (pow_pos qp.pos _).ne',
      Nat.factorization_mul xp.ne' (pow_pos pp.pos _).ne',Finsupp.add_apply,
      pp.factorization_pow,qp.factorization_pow,Finsupp.single_apply]
  have vp : (x*p^d*q^h).factorization p=x.factorization p+d := by simpa [Ne.symm diff] using val p
  have vq : (x*p^d*q^h).factorization q=h := by simpa [diff,Nat.factorization_eq_zero_of_not_dvd fresh] using val q
  exact ⟨p,q,d,pp,qp,diff,odd,dp,by omega,by omega,by rwa [vq,vp]⟩

theorem irreducible_iff {n : ℕ} : Irreducible n ↔ Erdos1052.IsUnitaryPerfect n ∧ ¬Removable n := by
  constructor
  · rintro ⟨hn,irr⟩
    refine ⟨hn,fun rem=>?_⟩
    obtain ⟨x,s⟩ := findPredecessor hn.2 rem
    exact irr ⟨x,(preserves s).mpr hn,s⟩
  · rintro ⟨hn,no⟩
    exact ⟨hn,fun ⟨_,_,s⟩=>no (removableOfStep s)⟩

theorem finite_iff_no_local_exchange :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
    {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ¬Removable n}.Finite := by
  simpa only [irreducible_iff] using finite_iff_irreducible

#print axioms preserves
#print axioms finite_iff_no_local_exchange
end Erdos1052.ComponentExchange

