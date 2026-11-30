import ThreeSevenTransfer1052

/-! An exact cofactor correspondence between unitary perfect numbers with 3-adic
exponents seven and five. Prime powers outside the displayed support are arbitrary. -/
namespace Erdos1052.BlockExchange
open Finset FablePrefixGap1052
open FablePrivate1052 (usigma usigma_mul usigma_of_isUnitaryPerfect isUnitaryPerfect_of_usigma)
set_option maxRecDepth 8192

def oldBlock : ℕ := 3^7*23*137*547
def newBlock : ℕ := 3^5*31*61

private theorem oldFac (q : ℕ) : oldBlock.factorization q =
    (if 3=q then 7 else 0)+(if 23=q then 1 else 0)+
    (if 137=q then 1 else 0)+(if 547=q then 1 else 0) := by
  simp (disch := decide) only [oldBlock,Nat.factorization_mul, Finsupp.add_apply,
    Nat.prime_three.factorization_pow,(by decide : Nat.Prime 23).factorization,
    (by decide : Nat.Prime 137).factorization,(by decide : Nat.Prime 547).factorization,
    Finsupp.single_apply]

private theorem newFac (q : ℕ) : newBlock.factorization q =
    (if 3=q then 5 else 0)+(if 31=q then 1 else 0)+(if 61=q then 1 else 0) := by
  simp (disch := decide) only [newBlock,Nat.factorization_mul, Finsupp.add_apply,
    Nat.prime_three.factorization_pow,(by decide : Nat.Prime 31).factorization,
    (by decide : Nat.Prime 61).factorization,Finsupp.single_apply]


private theorem ratioEquality : usigma oldBlock * newBlock = usigma newBlock * oldBlock := by
  simp (disch := decide) only [oldBlock,newBlock,usigma_mul]
  have a : usigma (3^7)=2188 := by decide +kernel
  have b : usigma (3^5)=244 := by decide +kernel
  rw [a,b,(by decide +kernel : usigma 23=24),(by decide +kernel : usigma 137=138),
    (by decide +kernel : usigma 547=548),(by decide +kernel : usigma 31=32),
    (by decide +kernel : usigma 61=62)]
  decide


def ports : Finset ℕ := {23,31,61,137,547}
def support : Finset ℕ := insert 3 ports
def Clean (m : ℕ) : Prop := ∀p∈support,m.factorization p=0
def Slice (e absent n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ n.factorization 3=e ∧ n.factorization absent=0 ∧
  ∀p∈ports,n.factorization p≤1

private theorem supplies {n p q e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ex : n.factorization p=e) (pos : 0<e) (qp : q.Prime) (odd : q≠2)
    (dv : q∣1+p^e) : 0<n.factorization q := by
  have mem : p∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,ex]
    omega
  have edge := succ_dvd hn mem
  rw [ex] at edge
  have haveq := odd_prime_mem hn qp odd (dv.trans edge)
  exact qp.factorization_pos_of_dvd hn.2.ne' (Nat.mem_primeFactors.mp haveq).2.1

private theorem sevenProfile {n : ℕ} (h : Slice 7 31 n) :
    ∀q∈support,n.factorization q=oldBlock.factorization q := by
  obtain ⟨hn,exp,absent,cap⟩ := h
  have one {q : ℕ} (mem : q∈ports) (pos : 0<n.factorization q) : n.factorization q=1 := by
    have := cap q mem
    omega
  have s547 := one (by decide : 547∈ports) (supplies hn exp (by decide) (by decide) (by decide) (by decide))
  have s137 := one (by decide : 137∈ports) (supplies hn s547 (by decide) (by decide) (by decide) (by decide))
  have s23 := one (by decide : 23∈ports) (supplies hn s137 (by decide) (by decide) (by decide) (by decide))
  have z61 : n.factorization 61=0 := by
    by_contra! hp
    have ex := one (by decide : 61∈ports) (by omega)
    have := supplies hn ex (by decide) (by decide : Nat.Prime 31) (by decide) (by decide)
    omega
  intro q mem
  simp only [support,ports,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [oldFac,exp,absent,s547,s137,s23,z61]

private theorem fiveProfile {n : ℕ} (h : Slice 5 23 n) :
    ∀q∈support,n.factorization q=newBlock.factorization q := by
  obtain ⟨hn,exp,absent,cap⟩ := h
  have one {q : ℕ} (mem : q∈ports) (pos : 0<n.factorization q) : n.factorization q=1 := by
    have := cap q mem
    omega
  have s61 := one (by decide : 61∈ports) (supplies hn exp (by decide) (by decide) (by decide) (by decide))
  have s31 := one (by decide : 31∈ports) (supplies hn s61 (by decide) (by decide) (by decide) (by decide))
  have z137 : n.factorization 137=0 := by
    by_contra! hp
    have ex := one (by decide : 137∈ports) (by omega)
    have := supplies hn ex (by decide) (by decide : Nat.Prime 23) (by decide) (by decide)
    omega
  have z547 : n.factorization 547=0 := by
    by_contra! hp
    have ex := one (by decide : 547∈ports) (by omega)
    have := supplies hn ex (by decide) (by decide : Nat.Prime 137) (by decide) (by decide)
    omega
  intro q mem
  simp only [support,ports,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [newFac,exp,absent,s61,s31,z137,z547]

private theorem zeroOutside {q : ℕ} (out : q∉support) :
    oldBlock.factorization q=0 ∧ newBlock.factorization q=0 := by
  simp only [support,ports,mem_insert,mem_singleton,not_or] at out
  obtain ⟨a,b,c,d,e,f⟩ := out
  simp [oldFac,newFac,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e,Ne.symm f]

private theorem extractBlock {B n : ℕ} (hb : B≠0) (hn : 0<n)
    (out : ∀q∉support,B.factorization q=0)
    (same : ∀q∈support,n.factorization q=B.factorization q) :
    ∃m,0 < m ∧ Clean m ∧ n=B*m := by
  have dv : B∣n := by
    apply (Nat.factorization_le_iff_dvd hb hn.ne').mp
    intro q
    by_cases mem : q∈support
    · exact (same q mem).ge
    · rw [out q mem]
      exact Nat.zero_le _
  obtain ⟨m,hm⟩ := dv
  have mp : 0 < m := by
    by_contra! z
    have : m=0 := by omega
    simp_all
  refine ⟨m,mp,?_,hm⟩
  intro q mem
  have add : n.factorization q=B.factorization q+m.factorization q := by
    rw [hm,Nat.factorization_mul hb mp.ne',Finsupp.add_apply]
  have := same q mem
  omega

private theorem bothCoprime {m : ℕ} (hm : 0 < m) (cl : Clean m) :
    oldBlock.Coprime m ∧ newBlock.Coprime m := by
  have each {q : ℕ} (qp : q.Prime) (mem : q∈support) : q.Coprime m := by
    apply qp.coprime_iff_not_dvd.mpr
    intro dvd
    have := qp.factorization_pos_of_dvd hm.ne' dvd
    have := cl q mem
    omega
  have a := each (by decide : Nat.Prime 3) (by decide)
  have b := each (by decide : Nat.Prime 23) (by decide)
  have c := each (by decide : Nat.Prime 137) (by decide)
  have d := each (by decide : Nat.Prime 547) (by decide)
  have f := each (by decide : Nat.Prime 31) (by decide)
  have g := each (by decide : Nat.Prime 61) (by decide)
  exact ⟨(((a.pow_left 7).mul_left b).mul_left c).mul_left d,((a.pow_left 5).mul_left f).mul_left g⟩

theorem swap {A B m : ℕ} (ha : 0<A) (hb : 0<B) (hm : 0 < m)
    (ac : A.Coprime m) (bc : B.Coprime m) (ratio : usigma A*B=usigma B*A)
    (hand : Erdos1052.IsUnitaryPerfect (A*m)) : Erdos1052.IsUnitaryPerfect (B*m) := by
  apply isUnitaryPerfect_of_usigma (Nat.mul_pos hb hm)
  rw [usigma_mul bc]
  have w := usigma_of_isUnitaryPerfect hand
  rw [usigma_mul ac] at w
  apply Nat.eq_of_mul_eq_mul_left ha
  calc
    A*(usigma B*usigma m) = (usigma B*A)*usigma m := by ring
    _ = (usigma A*B)*usigma m := by rw [ratio]
    _ = B*(usigma A*usigma m) := by ring
    _ = A*(2*(B*m)) := by rw [w]; ring

theorem exchange_iff {m : ℕ} (hm : 0 < m) (cl : Clean m) :
    Erdos1052.IsUnitaryPerfect (oldBlock*m) ↔ Erdos1052.IsUnitaryPerfect (newBlock*m) := by
  obtain ⟨old,new⟩ := bothCoprime hm cl
  exact ⟨swap (by decide) (by decide) hm old new ratioEquality,
    swap (by decide) (by decide) hm new old ratioEquality.symm⟩

private theorem compatible {B m : ℕ} (hb : B≠0) (hm : 0 < m) (cl : Clean m) (q : ℕ)
    (mem : q∈support) : (B*m).factorization q=B.factorization q := by
  rw [Nat.factorization_mul hb hm.ne',Finsupp.add_apply,cl q mem,add_zero]

private theorem oldSlice {m : ℕ} (hm : 0 < m) (cl : Clean m) (h : Erdos1052.IsUnitaryPerfect (oldBlock*m)) :
    Slice 7 31 (oldBlock*m) := by
  have atq := compatible (by decide : oldBlock≠0) hm cl
  refine ⟨h,(atq 3 (by decide)).trans (by simp [oldFac]),
    (atq 31 (by decide)).trans (by simp [oldFac]),?_⟩
  intro p hp
  rw [atq p (mem_insert_of_mem hp)]
  simp only [ports,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp [oldFac]

private theorem newSlice {m : ℕ} (hm : 0 < m) (cl : Clean m) (h : Erdos1052.IsUnitaryPerfect (newBlock*m)) :
    Slice 5 23 (newBlock*m) := by
  have atq := compatible (by decide : newBlock≠0) hm cl
  refine ⟨h,(atq 3 (by decide)).trans (by simp [newFac]),
    (atq 23 (by decide)).trans (by simp [newFac]),?_⟩
  intro p hp
  rw [atq p (mem_insert_of_mem hp)]
  simp only [ports,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp [newFac]

def toFive (n : ℕ) := newBlock*(n/oldBlock)
def toSeven (n : ℕ) := oldBlock*(n/newBlock)

theorem forward {n : ℕ} (h : Slice 7 31 n) :
    Slice 5 23 (toFive n) ∧ toSeven (toFive n)=n ∧
    ∀p∉support,(toFive n).factorization p=n.factorization p := by
  obtain ⟨m,mp,cl,hm⟩ := extractBlock (by decide : oldBlock≠0) h.1.2
    (fun _ ho=>(zeroOutside ho).1) (sevenProfile h)
  have ok := h.1
  rw [hm] at ok ⊢
  simp only [toFive,toSeven,Nat.mul_div_cancel_left _ (by decide : 0<oldBlock),
    Nat.mul_div_cancel_left _ (by decide : 0<newBlock)]
  refine ⟨newSlice mp cl ((exchange_iff mp cl).mp ok),True.intro,?_⟩
  intro q out
  rw [Nat.factorization_mul (by decide : oldBlock≠0) mp.ne',Nat.factorization_mul (by decide : newBlock≠0) mp.ne']
  simp [(zeroOutside out).1,(zeroOutside out).2]

theorem backward {n : ℕ} (h : Slice 5 23 n) :
    Slice 7 31 (toSeven n) ∧ toFive (toSeven n)=n := by
  obtain ⟨m,mp,cl,hm⟩ := extractBlock (by decide : newBlock≠0) h.1.2
    (fun _ ho=>(zeroOutside ho).2) (fiveProfile h)
  have ok := h.1
  rw [hm] at ok ⊢
  simp only [toFive,toSeven,Nat.mul_div_cancel_left _ (by decide : 0<oldBlock),
    Nat.mul_div_cancel_left _ (by decide : 0<newBlock)]
  exact ⟨oldSlice mp cl ((exchange_iff mp cl).mpr ok),True.intro⟩

def sevenFiveEquiv : {n // Slice 7 31 n} ≃ {n // Slice 5 23 n} where
  toFun n := ⟨toFive n.val,(forward n.property).1⟩
  invFun n := ⟨toSeven n.val,(backward n.property).1⟩
  left_inv n := Subtype.ext (forward n.property).2.1
  right_inv n := Subtype.ext (backward n.property).2

theorem finite_without_seven_iff :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔
      {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ ¬Slice 7 31 n}.Finite := by
  constructor
  · exact fun fin=>fin.subset (fun _ h=>h.1)
  · intro fin
    apply (fin.union (fin.image toSeven)).subset
    intro n hn
    by_cases h : Slice 7 31 n
    · have ⟨five,inv,_⟩ := forward h
      right
      exact ⟨toFive n,⟨five.1,fun bad=>by exact (by decide : (5:ℕ)≠7) (five.2.1.symm.trans bad.2.1)⟩,inv⟩
    · exact Or.inl ⟨hn,h⟩

#print axioms sevenFiveEquiv
#print axioms finite_without_seven_iff
end Erdos1052.BlockExchange

