import FableSieveTail1052

/-! The integers whose successor has a sufficiently large square divisor
have a uniformly summable reciprocal tail. No primality assumption is needed. -/
namespace Erdos1052.SquareDivisorTail
open Finset FableSieveTail1052

def LargeSquare (p : ℕ) : Prop := ∃d : ℕ,(p.log2+1)^2≤d ∧ d^2∣p+1

theorem reciprocalSquares {M : ℕ} (mp : 0<M) (S : Finset ℕ) (lo : ∀d∈S,M≤d) :
    (∑d∈S,1/(d:ℝ)^2)≤2/(M:ℝ) := by
  apply telescopeBound (g:=fun d=>2/(d:ℝ)) (fun _=>by positivity) (fun _=>by positivity) _ S lo
  intro d hd
  have dp : 0<(d:ℝ) := by exact_mod_cast (mp.trans_le hd)
  have dl : (1:ℝ)≤d := by exact_mod_cast (show 1≤d by omega)
  push_cast
  field_simp
  nlinarith only [dl,dp]

theorem squareBlock (W : Finset ℕ) (j : ℕ) (block : ∀p∈W,p.log2=j)
    (square : ∀p∈W,LargeSquare p) :
    (W.card:ℝ)≤(2:ℝ)^j*(4/((j:ℝ)+1)^2) := by
  classical
  let N := 2^(j+1)
  let M := (j+1)^2
  let S := Icc M N
  let F := fun d : ℕ=>(range N).filter (fun p=>d^2∣p+1)
  have top (p : ℕ) (hp : p∈W) : p<N := by
    change p<2^(j+1)
    rw [←block p hp]
    exact Nat.lt_log2_self
  have cover : W⊆S.biUnion F := by
    intro p hp
    obtain ⟨d,low,dv⟩ := square p hp
    rw [block p hp] at low
    have fit := Nat.le_of_dvd (by omega : 0<p+1) dv
    have pos : 0<(j+1)^2 := by positivity
    have ds : d≤d^2 := by nlinarith [Nat.mul_le_mul_left d (show 1≤d by omega)]
    exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨low,ds.trans (fit.trans (top p hp))⟩,mem_filter.mpr ⟨mem_range.mpr (top p hp),dv⟩⟩
  have cnt : W.card≤∑d∈S,N/d^2 := by
    apply (card_le_card cover).trans
    apply card_biUnion_le.trans_eq
    exact sum_congr rfl (fun d _=>Nat.card_multiples N (d^2))
  have rc : (W.card:ℝ)≤∑d∈S,((N/d^2:ℕ):ℝ) := by exact_mod_cast cnt
  have rd := sum_le_sum (s:=S) (fun d _=>(Nat.cast_div_le : ((N/d^2:ℕ):ℝ)≤(N:ℝ)/((d^2:ℕ):ℝ)))
  push_cast at rd
  have tail := reciprocalSquares (by dsimp [M]; positivity : 0<M) S (fun d hd=>(mem_Icc.mp hd).1)
  have adj := mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg (α:=ℝ) N)
  rw [mul_sum] at adj
  simp only [mul_one_div] at adj
  apply (rc.trans rd).trans (adj.trans_eq ?_)
  dsimp [M,N]
  push_cast
  rw [pow_succ]
  ring

theorem squareTail {ε : ℝ} (ep : 0<ε) : ∃A : ℕ,∀W : Finset ℕ,
    (∀p∈W,A<p ∧ LargeSquare p) → (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  have sq : Summable (fun j : ℕ=>(((j:ℝ)+1)^2)⁻¹) := by
    have id := Real.summable_nat_pow_inv.mpr (show 1<2 by decide)
    have shift := (summable_nat_add_iff (f:=fun k : ℕ=>((k:ℝ)^2)⁻¹) 1).mpr id
    simpa using shift
  have sm : Summable (fun j : ℕ=>4/((j:ℝ)+1)^2) := by
    simpa only [div_eq_mul_inv] using sq.mul_left 4
  obtain ⟨A,tail⟩ := dyadicUniformTail sm (fun _=>by positivity) ep
  refine ⟨A,?_⟩
  intro W data
  apply tail W (fun p hp=>(data p hp).1)
  intro j
  apply squareBlock _ j (fun _ hp=>(mem_filter.mp hp).2) (fun p hp=>(data p (mem_filter.mp hp).1).2)

#print axioms squareTail
end Erdos1052.SquareDivisorTail
