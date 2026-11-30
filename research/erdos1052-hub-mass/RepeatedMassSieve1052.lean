import VerifiedUpperSieve1052
import FablePrefixGap1052

/-! A bound on the reciprocal mass of repeated bases gives uniform
tightness of all simple-prime reciprocal sums without a matching hypothesis. -/
namespace Erdos1052.RepeatedMassSieve
open Finset FableSaturatedSupply1052 PrimeSieve

theorem simpleTail (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
      (∑q∈FablePrefixGap1052.repeats n,(q:ℝ)⁻¹)≤H →
      ∀W : Finset ℕ,W⊆FablePrefixGap1052.simples n → (∀p∈W,A<p) →
      (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  obtain ⟨J₁,big⟩ := large_eventually 1
  obtain ⟨J₂,wnd⟩ := TallSmoothMass.sqrtWindowEventually H 1
  let J := max J₁ J₂
  let y := fun j : ℕ=>2^(Nat.sqrt (j/4))
  have window (j : ℕ) (hj : J≤j) : (y j)^4≤2^j ∧
      Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2≤Real.log ((y j:ℝ)+1) := by
    obtain ⟨_,vw,_,log⟩ := wnd j ((le_max_right ..).trans hj)
    refine ⟨?_,log⟩
    dsimp only [y]
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A,tail⟩ := FableSieveTail1052.windowTail (by dsimp [upperConstant]; positivity) sieveUpper H y J window ep
  refine ⟨A,?_⟩
  intro n hn bound W sub high
  apply tail n hn _ bound _ W sub high
  intro j q hj qp q2 qy out
  by_contra! tall
  have inc : q∈tallSet n j := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨qy.trans (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_self _)),qp⟩,q2,tall⟩
  have src := (tall_source hn (show 1≤1 by decide) (big j ((le_max_left ..).trans hj)) inc).1
  exact out src

#print axioms simpleTail
end Erdos1052.RepeatedMassSieve
