import ElementaryExchange1052
import SevenFiveBijection1052

/-! Finite branching and a decreasing rank for adding one component while
raising an existing exponent and preserving the unitary divisor ratio. -/
namespace Erdos1052.ComponentExchange
open Finset
open FablePrivate1052 (usigma usigma_mul usigma_of_isUnitaryPerfect isUnitaryPerfect_of_usigma)

inductive Step (x : ℕ) : ℕ → Prop where
  | grow {p q d h : ℕ} (xp : 0<x) (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
      (odd : q≠2) (used : 0<x.factorization p) (fresh : ¬q∣x) (dp : 0<d) (hp : 0<h)
      (balance : (p^d-1)*q^h=p^(x.factorization p+d)+1) : Step x (x*p^d*q^h)

def expansion (x p d : ℕ) : ℕ :=
  x*p^d*((p^(x.factorization p+d)+1)/(p^d-1))

def candidates (x : ℕ) : Finset ℕ := {expansion x 2 1,expansion x 2 2,expansion x 3 1}

private theorem valStep {x p q d h : ℕ} (xp : 0<x) (pp : p.Prime) (qp : q.Prime) (r : ℕ) :
    (x*p^d*q^h).factorization r=x.factorization r+(if p=r then d else 0)+(if q=r then h else 0) := by
  simp only [Nat.factorization_mul (Nat.mul_pos xp (pow_pos pp.pos _)).ne' (pow_pos qp.pos _).ne',
    Nat.factorization_mul xp.ne' (pow_pos pp.pos _).ne',Finsupp.add_apply,
    pp.factorization_pow,qp.factorization_pow,Finsupp.single_apply]

theorem stepInto {x y : ℕ} (s : Step x y) : x<y ∧ y∈candidates x := by
  obtain ⟨xp,pp,qp,diff,odd,used,fresh,dp,hp,eq⟩ := s
  rename_i p q d h
  have pd := Nat.pow_le_pow_right (n:=p) pp.pos (show 1≤d by omega)
  have big : 1<p^d := by exact lt_of_lt_of_le pp.one_lt (by simpa using pd)
  have qpos := pow_pos qp.pos h
  have xy := Nat.mul_lt_mul_of_pos_left big xp
  have yy := Nat.le_mul_of_pos_right (x*p^d) qpos
  refine ⟨by simpa using (lt_of_lt_of_le xy yy),?_⟩
  have pos : 0<p^d-1 := by omega
  have dvd : p^d-1∣p^(x.factorization p+d)+1 := ⟨q^h,eq.symm⟩
  have form : expansion x p d=x*p^d*q^h := by
    unfold expansion
    rw [←eq,Nat.mul_div_cancel_left _ pos]
  rw [←form]
  rcases exchangeShapes pp.two_le dp dvd with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> simp [candidates]

def rank (B x : ℕ) := 2*(B-x.factorization 2)+x.factorization 3%2

theorem guardedStep {B x y : ℕ} (res : B%18=9) (before : x.factorization 2<B) (s : Step x y) :
    y.factorization 2<B ∧ rank B y<rank B x := by
  obtain ⟨xp,pp,qp,diff,odd,used,fresh,dp,hp,eq⟩ := s
  rename_i p q d h
  have v := valStep (d:=d) (h:=h) xp pp qp
  have dvd : p^d-1∣p^(x.factorization p+d)+1 := ⟨q^h,eq.symm⟩
  rcases exchangeShapes pp.two_le dp dvd with ⟨rfl,dd⟩|⟨rfl,rfl⟩
  · have v2 : (x*2^d*q^h).factorization 2=x.factorization 2+d := by simp [v,odd]
    have ne : x.factorization 2+d≠B := by
      intro same
      apply binaryBarrier res qp (s:=2^d-1) (by rcases dd with rfl|rfl <;> decide)
      simpa [same] using eq
    have bound : x.factorization 2+d<B := by
      rcases dd with rfl|rfl
      · omega
      · have z := binaryTwoOdd (e:=x.factorization 2+2) dvd
        omega
    constructor
    · simpa [v2] using bound
    · unfold rank
      rw [v2]
      omega
  · have v2 : (x*3^1*q^h).factorization 2=x.factorization 2 := by simpa [odd] using v 2
    have v3 : (x*3^1*q^h).factorization 3=x.factorization 3+1 := by simpa [Ne.symm diff] using v 3
    have ev := ternaryEven qp odd eq
    refine ⟨v2 ▸ before,?_⟩
    unfold rank
    rw [v2,v3]
    omega


inductive Reach : ℕ → ℕ → Prop where
  | same (x : ℕ) : Reach x x
  | cons {x y z : ℕ} : Step x y → Reach y z → Reach x z

theorem appendStep {x y z : ℕ} (path : Reach x y) (s : Step y z) : Reach x z := by
  induction path with
  | same => exact Reach.cons s (Reach.same _)
  | cons step rest ih => exact Reach.cons step (ih s)

def tree (x : ℕ) : ℕ → Finset ℕ
  | 0 => {x}
  | k+1 => insert x ((candidates x).biUnion (fun y=>tree y k))

private theorem covers {B : ℕ} (res : B%18=9) (k : ℕ) :
    ∀{x z : ℕ}, x.factorization 2<B → rank B x≤k → Reach x z → z∈tree x k := by
  induction k with
  | zero =>
    intro x z before small path
    cases path with
    | same => simp [tree]
    | cons s tail => have := (guardedStep res before s).2; omega
  | succ k ih =>
    intro x z before small path
    cases path with
    | same => simp [tree]
    | cons s tail =>
      obtain ⟨ok,lt⟩ := guardedStep res before s
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,(stepInto s).2,ih ok (by omega) tail⟩)

theorem boundedReach {x y : ℕ} (path : Reach x y) : y∈tree x 37 := by
  let a := x.factorization 2
  let B := 18*((a+9)/18)+9
  have res : B%18=9 := by dsimp [B]; omega
  apply covers res 37 (x:=x) (z:=y) _ _ path
  · change a<B
    dsimp [B]
    omega
  · change 2*(B-a)+x.factorization 3%2≤37
    dsimp [B]
    omega

def Irreducible (n : ℕ) : Prop :=
  Erdos1052.IsUnitaryPerfect n ∧ ¬∃x,Erdos1052.IsUnitaryPerfect x ∧ Step x n

theorem fromIrreducible (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃x,Irreducible x ∧ Reach x n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases pred : ∃x,Erdos1052.IsUnitaryPerfect x ∧ Step x n
    · obtain ⟨y,hy,s⟩ := pred
      obtain ⟨x,hx,path⟩ := ih y (stepInto s).1 hy
      exact ⟨x,hx,appendStep path s⟩
    · exact ⟨n,⟨hn,pred⟩,Reach.same n⟩

theorem finite_iff_irreducible :
    {n : ℕ | Erdos1052.IsUnitaryPerfect n}.Finite ↔ {n : ℕ | Irreducible n}.Finite := by
  constructor
  · exact fun fin=>fin.subset (fun _ h=>h.1)
  · intro fin
    apply (fin.biUnion (fun x _=>(tree x 37).finite_toSet)).subset
    intro n hn
    obtain ⟨x,hx,path⟩ := fromIrreducible n hn
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,boundedReach path⟩⟩

#print axioms stepInto
#print axioms guardedStep
#print axioms boundedReach
#print axioms finite_iff_irreducible
end Erdos1052.ComponentExchange

