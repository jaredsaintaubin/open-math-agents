import SaturatedPowerWindow1052

/-! The public sieve target reduces to one reciprocal sum on a smaller family,
under the explicit sieve and matching hypotheses. -/
namespace Erdos1052.TallSmoothMass
open PrimitiveSmooth1052 FableSaturatedSupply1052 FableSieveTail1052

noncomputable def remaining (n j a h : ℕ) :=
  roughSet n j (Nat.sqrt (j/4)) ∩ giantSet n j a h

theorem remainingMass (K a h D : ℕ) (kp : 1≤K) (ap : 0<a) (H : ℝ) :
    ∃J : ℕ,∀n j : ℕ,J≤j → Erdos1052.IsUnitaryPerfect n →
      (∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
        (∀q∈A,fullEdge n q (f q)) → A.card≤K) →
      Saturated n j →
      D≤j/4/(Nat.sqrt (j/4)+1) ∧ H<∑q∈remaining n j a h,(q:ℝ)⁻¹ := by
  classical
  let B := (K+4*a*(4*(a*3)+1)*K^2)+(K+h*K^2)
  obtain ⟨J₁,h₁⟩ := escapingMass K D kp (H+B)
  obtain ⟨J₂,h₂⟩ := large_eventually K
  refine ⟨max J₁ (max J₂ (4*(16^(max 16 (a*K)))^a)),?_⟩
  intro n j hj hn mt sat
  have large := h₂ j (((le_max_left ..).trans (le_max_right ..)).trans hj)
  have thr := thr_of_le kp large (((le_max_right ..).trans (le_max_right ..)).trans hj)
  obtain ⟨dil,low⟩ := h₁ n j ((le_max_left ..).trans hj) hn mt sat
  let R := roughSet n j (Nat.sqrt (j/4))
  let G := remaining n j a h
  have rt : R⊆tallSet n j := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have sub : R\G ⊆ relSet n j a∪uniSet n j h := by
    intro q hq
    obtain ⟨inR,out⟩ := Finset.mem_sdiff.mp hq
    have cover := tall_cover n j a h (rt inR)
    rcases Finset.mem_union.mp cover with u|u
    · rcases Finset.mem_union.mp u with g|r
      · exact False.elim (out (Finset.mem_inter.mpr ⟨inR,g⟩))
      · exact Finset.mem_union_left _ r
    · exact Finset.mem_union_right _ u
  have card := ((Finset.card_le_card sub).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add (relSet_card hn kp ap large thr mt) (uniSet_card (h:=h) hn kp large mt))
  have exc : ∑q∈R\G,(q:ℝ)⁻¹ ≤ B := by
    have step := Finset.sum_le_sum (fun q (hq : q∈R\G)=>show (q:ℝ)⁻¹≤1 from
      inv_le_one_of_one_le₀ (by exact_mod_cast (tall_prime (rt (Finset.mem_sdiff.mp hq).1)).1.one_le))
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at step
    exact step.trans (by exact_mod_cast card)
  have split := Finset.sum_sdiff (show G⊆R from Finset.inter_subset_left) (f:=fun q : ℕ=>(q:ℝ)⁻¹)
  change H+(B:ℝ)<∑q∈R,(q:ℝ)⁻¹ at low
  exact ⟨dil,by change H<∑q∈G,(q:ℝ)⁻¹; linarith only [low,exc,split]⟩

/-- Boundedness is required only at scales in the original public H2 frame.
The bound may depend on the retained component product c. -/
def BoundedRemaining (a h : ℕ) : Prop :=
  ∀c : ℕ,∃J B : ℕ,∃H : ℝ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
    4≤P.card → ∀U : Finset ℕ,U⊆R → (∏p∈U,p^n.factorization p)=c →
    (∀i∈U,∀q∈R\U,i^n.factorization i≤q^n.factorization q) →
    (R\U).Nonempty →
    let m := (n.primeFactors\(R\U)).card
    B < m → (∀q∈R\U,B<q^n.factorization q) →
    ∀j : ℕ,J≤j → 2^j ≤ m → (∑q∈remaining n j a h,(q:ℝ)⁻¹)≤H

theorem publicH2_of_boundedRemaining {K a h : ℕ} {C : ℝ} (kp : 1≤K) (ap : 0<a)
    (nonneg : 0≤C) (sieve : SieveUpper C) (matching : MatchingBound K)
    (bounded : BoundedRemaining a h) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  apply H2_of_sieve nonneg sieve
  intro c D dp
  obtain ⟨J,B,H,upper⟩ := bounded c
  obtain ⟨J₁,lower⟩ := remainingMass K a h 1 kp ap H
  obtain ⟨J₂,big⟩ := large_eventually K
  let A := 2^(max J (max J₁ J₂))
  refine ⟨A,B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted ne far missing
  let P := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
  let m := (n.primeFactors\(R\U)).card
  have lim := upper n hn four U sub prod sorted ne far missing
  have empty : (P.filter (fun p=>A<p ∧ p ≤ m ∧ Saturated n p.log2))=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p pf
    obtain ⟨pm,large,small,sat⟩ := Finset.mem_filter.mp pf
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp pm).1
    have lev := (Nat.le_log2 prime.ne_zero).mpr large.le
    change max J (max J₁ J₂)≤p.log2 at lev
    have jl := ((le_max_left ..).trans (le_max_right ..)).trans lev
    have jbig := big p.log2 (((le_max_right ..).trans (le_max_right ..)).trans lev)
    have mt : ∀V⊆tallSet n p.log2,∀f : ℕ→ℕ,Set.InjOn f (V:Set ℕ) →
        (∀q∈V,fullEdge n q (f q)) → V.card≤K :=
      fun V inc f inj edges=>matching n hn four V
        (fun q hq=>Finset.mem_filter.mp (tall_source hn kp jbig (inc hq)).1) f inj edges
    have lo := (lower n p.log2 jl hn mt sat).2
    have hi := lim p.log2 ((le_max_left ..).trans lev) ((Nat.log2_self_le prime.ne_zero).trans small)
    exact (not_lt_of_ge hi) lo
  change (∑p∈P.filter (fun p=>A<p ∧ p ≤ m ∧ Saturated n p.log2),1/((p:ℚ)+1)) ≤ 1/(D:ℚ)
  rw [empty,Finset.sum_empty]
  positivity

#print axioms remainingMass
#print axioms publicH2_of_boundedRemaining
end Erdos1052.TallSmoothMass
