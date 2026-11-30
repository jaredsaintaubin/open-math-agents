import MixedBox1052
import PrimitiveMaximumBudget1052

/-! Uniform separation of large shared index divisors for comparable component sizes. -/
namespace Erdos1052.MixedBox
open PrimitiveSmooth1052 Polynomial

/-- Some permitted prime power supplies a fixed fraction of the component's logarithmic size.
The density hypothesis on the totient has no restriction on the prime base. -/
theorem heavyRecipient {n p G J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mem : p∈repeatedSources n)
    (E : Finset ℕ) (cap : E.card ≤ J) (closed : ∀r,fullEdge n p r → r∈E)
    (density : n.factorization p ≤ G*(2*n.factorization p).totient) :
    ∃r∈E, r.Prime ∧ r≠2 ∧ ∃k : ℕ, 0<k ∧ r^k∣p^(n.factorization p)+1 ∧
      p^(n.factorization p)≤(r^k)^(8*G*J) := by
  classical
  let e := n.factorization p
  let I := indexLargest (2*e)
  let V := primitiveValue p e
  let T := E∩n.primeFactors.erase 2
  let Z := ∏r∈T,r^(n.factorization r)
  let W := V.gcd Z
  let t := (2*e).totient
  let basePower := (p-1)^t
  obtain ⟨pn,p2,er⟩ := Finset.mem_filter.mp mem
  have pp := Nat.prime_of_mem_primeFactors pn
  have ep : 0<e := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pn)
  have e2 : 2≤e := by change e≠1 at er; omega
  have p3 : 3≤p := by have := pp.two_le; omega
  have nz : 0<2*e := by omega
  have tp : 0<t := Nat.totient_pos.mpr nz
  have t2 : 2≤t := by
    obtain ⟨i,hi⟩ := Nat.totient_even (by omega : 2 < 2*e)
    change t=i+i at hi
    omega
  have x4 : 4≤basePower := (Nat.pow_le_pow_left (by omega : 2≤p-1) 2).trans (Nat.pow_le_pow_right (by omega) t2)
  have cost : I^2≤4*basePower := indexCost p3 ep
  have growth : basePower<V := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=p) (by omega : 1<2*e) (by omega)
  have zp : 0<Z := Finset.prod_pos fun r hr=>pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hr).2).2).pos _
  have vp : 0<V := (Nat.zero_le _).trans_lt growth
  have wp : 0<W := Nat.gcd_pos_of_pos_left _ vp
  have loc := primitiveMaxBudget hn {p} E (Finset.singleton_subset_iff.mpr mem) (by simpa using closed)
  simp only [Finset.prod_singleton] at loc
  have bounded : V∣I*W := dvd_mul_gcd_of_dvd_mul loc
  have ip : 0<I := by
    have two : 2∈(2*e).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right ..,nz.ne'⟩
    exact lt_of_lt_of_le (by decide : 0<2) (Finset.le_sup (f:=id) two)
  have le := Nat.le_of_dvd (Nat.mul_pos ip wp) bounded
  have xlt : basePower<4*W^2 := by
    have sq := Nat.pow_lt_pow_left (growth.trans_le le) (by decide : 2≠0)
    rw [mul_pow] at sq
    have c := Nat.mul_le_mul_right (W^2) cost
    by_contra! bad
    have d := Nat.mul_le_mul_left basePower bad
    nlinarith only [sq,c,d]
  have wlarge : 1<W := by
    by_contra! tiny
    have eq : W=1 := by omega
    rw [eq] at xlt
    omega
  have xpow : basePower≤W^4 := by
    apply xlt.le.trans
    rw [show W^4=W^2*W^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2≤W) 2)
  have support : W.primeFactors ⊆ T := by
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have dz : r∣Z := (Nat.dvd_of_mem_primeFactors hr).trans (Nat.gcd_dvd_right V Z)
    obtain ⟨s,hs,sd⟩ := (Prime.dvd_finsetProd_iff rp.prime _).mp dz
    have sp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_inter.mp hs).2).2
    exact (show r=s from (Nat.prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow sd)) ▸ hs
  have sz : W.primeFactors.card ≤ J := (Finset.card_le_card (support.trans Finset.inter_subset_left)).trans cap
  have minmem : W.minFac∈W.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,wp.ne'⟩
  obtain ⟨r,hr,top⟩ := W.primeFactors.exists_max_image (fun r=>r^W.factorization r) ⟨_,minmem⟩
  let k := W.factorization r
  have rp := Nat.prime_of_mem_primeFactors hr
  have kp : 0<k := rp.factorization_pos_of_dvd wp.ne' (Nat.dvd_of_mem_primeFactors hr)
  have wtop : W≤(r^k)^J := calc
    W = ∏s∈W.primeFactors,s^W.factorization s := Nat.prod_primeFactors_pow_factorization wp.ne'
    _ ≤ ∏_s∈W.primeFactors,r^k := Finset.prod_le_prod' top
    _ ≤ _ := by rw [Finset.prod_const]; exact Nat.pow_le_pow_right (pow_pos rp.pos _) sz
  have sd := (rp.pow_dvd_iff_le_factorization wp.ne').mpr (le_refl k)
  refine ⟨r,(Finset.mem_inter.mp (support hr)).1,rp,(Finset.mem_erase.mp (Finset.mem_inter.mp (support hr)).2).1,
    k,kp,(sd.trans (Nat.gcd_dvd_left V Z)).trans (valueDvd pp.one_lt ep),?_⟩
  have pb : p≤(p-1)^2 := by
    have eq : p=p-1+1 := by omega
    nlinarith [Nat.mul_le_mul (by omega : 2≤p-1) (show p-1≤p-1 from le_rfl)]
  change p^e≤_
  calc
    p^e ≤ ((p-1)^2)^(G*t) := (Nat.pow_le_pow_left pb e).trans (Nat.pow_le_pow_right (pow_pos (by omega : 0<p-1) 2) density)
    _ = basePower^(2*G) := by dsimp [basePower]; rw [←pow_mul,←pow_mul]; congr 1; ring
    _ ≤ (W^4)^(2*G) := Nat.pow_le_pow_left xpow _
    _ ≤ (((r^k)^J)^4)^(2*G) := Nat.pow_le_pow_left (Nat.pow_le_pow_left wtop _) _
    _ = _ := by rw [←pow_mul,←pow_mul]; congr 1; ring

/-- At comparable component sizes, exponents with sufficiently large pairwise gcds
need different recipient primes, even with varying composite exponents. -/
theorem mixedRank {n G J D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (dp : 0<D)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card ≤ J)
    (closed : ∀p∈P,∀r,fullEdge n p r → r∈E)
    (density : ∀p∈P, n.factorization p ≤ G*(2*n.factorization p).totient)
    (scale : ∀p∈P,∀q∈P,p^(n.factorization p) ≤ (q^(n.factorization q))^D)
    (shared : ∀p∈P,∀q∈P,p≠q → 2*(2*((8*G*J)*D)+1)^2 ≤
        (n.factorization p).gcd (n.factorization q)) :
    P.card ≤ E.card := by
  classical
  have ex (p : ℕ) (hp : p∈P) := heavyRecipient hn (mem hp) E cap (closed p hp) (density p hp)
  choose! r info using ex
  apply Finset.card_le_card_of_injOn r (fun p hp=>(info p hp).1)
  intro p hp q hq same
  by_contra diff
  obtain ⟨_,rp,r2,k,kp,pd,pm⟩ := info p hp
  obtain ⟨_,_,_,j,jp,qd,qm⟩ := info q hq
  rw [←same] at qd qm
  have pr (x : ℕ) (hx : x∈P) := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1
  have positive (x : ℕ) (hx : x∈P) := (pr x hx).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (mem hx)).1)
  exact (Nat.not_le_of_lt (comparableGcd (pr p hp) (pr q hq) diff rp r2 (positive p hp)
    (positive q hq) kp jp pd qd pm qm (scale p hp q hq) (scale q hq p hp) dp)) (shared p hp q hq diff)

#print axioms mixedRank
#print axioms heavyRecipient
end Erdos1052.MixedBox