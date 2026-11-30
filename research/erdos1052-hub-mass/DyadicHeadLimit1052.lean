import EscapingMatchedCore1052
import DyadicHeadExtension1052

/-! Product tests used to discard a finite simple-prime support. The parameter
delta includes the binary and repeated-prime contributions. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FablePrefixGap1052 FablePrefixGap1052.Graham FableTwoModFour1052

def marginScale : ℕ := 10^20

def bareUpper (X : ℕ) (S F : Finset ℕ) : ℚ :=
    (∏q∈S,(1+1/(q:ℚ)))*pathWeight X^F.card*(((2:ℚ)*X)/((2:ℚ)*X-4))

theorem dyadicNecessary (H : ℝ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    128≤n.factorization 2 → (∑r∈repeats n,(r:ℝ)⁻¹)≤H → (∀r∈repeats n,B<r) →
    ∀i : ℕ, 2 ≤ i →
    let X := 2^i
    let S := windowHead n X
    (2*(marginScale:ℚ)-1)/marginScale < bareUpper X S (freeHead S) := by
  classical
  let t : ℚ := 1+1/10^24
  have tp : (1:ℝ)<(t:ℝ) := by norm_num [t]
  obtain ⟨B,cap⟩ := productsNearOne H (Real.log_pos tp)
  refine ⟨B,?_⟩
  intro n hn ha mass high i ip
  let X := 2^i
  let S := windowHead n X
  let Y := 2*X-1
  have xp : 4≤X := (Nat.pow_le_pow_right (by decide : 0<2) ip)
  have yp : 4≤Y := by dsimp only [Y]; omega
  have ye : (Y:ℚ)=2*X-1 := by dsimp [Y]; rw [Nat.cast_sub (by omega : 1≤2*X)]; push_cast; ring
  have mers (p : ℕ) (_ : p∈simples n) (gt : X<p) (one : lop p=1) : Y≤p := by
    obtain ⟨k,eq⟩ := (lop_spec p).2.1 one
    have lt : i<k := by
      by_contra! ge
      have pw := Nat.pow_le_pow_right (by decide : 0<2) ge
      dsimp only [X] at gt
      omega
    have ge := Nat.pow_le_pow_right (by decide : 0<2) lt
    rw [pow_succ] at ge
    dsimp only [Y,X]
    omega
  let U := bareUpper X S (freeHead S)
  let c : ℚ := (2*(marginScale:ℚ)-1)/marginScale
  change c<U
  by_contra! hU
  have win : (∏p∈simples n,(1+1/(p:ℚ)))≤U*(∏q∈hubEnds n,pathWeight q) := by
    apply (simpleWindowProductFree hn xp yp mers).trans_eq
    dsimp only [U,bareUpper,S]
    rw [ye]
    ring_nf
  have bin : 1+1/(2:ℚ)^n.factorization 2 ≤ 1+1/2^128 :=
    (binary_le (m:=128) ha)
  have hubpos : (0:ℚ)≤∏q∈hubEnds n,pathWeight q := hub_nonneg n
  have sb := mul_le_mul bin win (prod_nonneg (fun _ _=>by positivity)) (by norm_num)
  have full := prefix_le (n:=n) (repeats n) (Subset.refl _)
  rw [Finset.sdiff_self,Finset.sdiff_empty,OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn] at full
  let R := (∏p∈repeats n,(1+1/(p:ℚ)^n.factorization p))
  have non : 0≤R := prod_nonneg (fun _ _=>by positivity)
  have ub := cap n hn mass high
  rw [Real.exp_log (by linarith : (0:ℝ)<(t:ℝ))] at ub
  have rat : R*(∏q∈hubEnds n,pathWeight q) ≤ t := by
    apply (Rat.cast_le (K:=ℝ)).mp
    dsimp only [R,pathWeight]
    push_cast
    exact ub
  let b : ℚ := 1+1/2^128
  have bp : 0≤b := by norm_num [b]
  have cp : 0≤b*c := by norm_num [b,c,marginScale]
  have lc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU hubpos) (mul_nonneg non bp)
  have uc := mul_le_mul_of_nonneg_left rat cp
  have exactGap : b*c*t<2 := by norm_num [b,c,t,marginScale]
  change (1+1/(2:ℚ)^n.factorization 2)*(∏p∈simples n,(1+1/(p:ℚ)))≤b*(U*(∏q∈hubEnds n,pathWeight q)) at sb
  have cur := mul_le_mul_of_nonneg_left sb non
  change 2 ≤ ((1+1/(2:ℚ)^n.factorization 2)*R)*(∏q∈simples n,(1+1/(q:ℚ))) at full
  apply (not_lt_of_ge _ exactGap)
  calc
    2 ≤ _ := full
    _ = R*((1+1/(2:ℚ)^n.factorization 2)*(∏q∈simples n,(1+1/(q:ℚ)))) := by ac_rfl
    _ ≤ _ := cur
    _ = (R*b)*(U*(∏q∈hubEnds n,pathWeight q)) := by ac_rfl
    _ ≤ _ := lc
    _ = (b*c)*(R*(∏q∈hubEnds n,pathWeight q)) := by ac_rfl
    _ ≤ _ := uc

#print axioms dyadicNecessary
end Erdos1052.RepeatedMassSieve

