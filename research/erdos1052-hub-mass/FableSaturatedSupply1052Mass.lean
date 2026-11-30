import FableSaturatedSupply1052Bridge

/-! The harmonic mass of the giant tall primes at a saturated scale (Erdős
problem 1052).

`FableSieveTail1052` says: at a saturated scale the tall primes carry most of
the harmonic mass of the window. This file moves the statement to the giant
tall primes of `FableSaturatedSupply1052Count`.

* `giantMass`: at a saturated scale the giant tall primes have harmonic mass
  above `H - (2 + log c₁) - (2 + log c₂)`. Here `H` is each real number that
  satisfies the window inequality of `tall_of_saturated`, and `c₁`, `c₂` are
  the two counts.
* `giantBudget`, `giantBudget_window`: the largest such bound.
* `H2_of_sieve_matching_giantMass`: the upper-bound sieve, a matching bound,
  and a bound `giantBudget` on the harmonic mass of the giant tall primes at
  large scales give H2 of reduction R2.H1.R3.H2.R1.H1.R3. The height function
  `h` is free.

`SieveUpper`, `MatchingBound` and `LightGiantH2` are hypotheses. This file
proves none of them. It does not prove H2. -/

namespace FableSaturatedSupply1052
open PrimitiveSmooth1052 FableSieveTail1052

/-- **The harmonic mass of the giant tall primes at a saturated scale.** -/
theorem giantMass {n j K a h : ℕ} {H : ℝ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (ap : 0<a) (large : Large K j) (thr : (16^(max 16 (a*K)))^a≤floorExp j)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1))
    (sat : Saturated n j) :
    H < (∑q∈giantSet n j a h,(q:ℝ)⁻¹)
      +(2+Real.log ((K+4*a*(4*(a*3)+1)*K^2 : ℕ):ℝ))+(2+Real.log ((K+h*K^2 : ℕ):ℝ)) := by
  classical
  by_contra! le
  have c₁ := relSet_card hn kp ap large thr matching
  have c₂ := uniSet_card (h:=h) hn kp large matching
  have pos (q : ℕ) (hq : q∈tallSet n j) : 1≤q := (tall_prime hq).1.one_le
  have s₁ : relSet n j a⊆tallSet n j := Finset.filter_subset ..
  have s₂ : uniSet n j h⊆tallSet n j := Finset.filter_subset ..
  have m₁ := harmonicCount (relSet n j a) (by omega : 1≤K+4*a*(4*(a*3)+1)*K^2)
    (fun q hq=>pos q (s₁ hq)) c₁
  have m₂ := harmonicCount (uniSet n j h) (by omega : 1≤K+h*K^2) (fun q hq=>pos q (s₂ hq)) c₂
  have non (S : Finset ℕ) : 0≤∑q∈S,(q:ℝ)⁻¹ :=
    Finset.sum_nonneg (fun q _=>inv_nonneg.mpr (Nat.cast_nonneg q))
  have u₁ := Finset.sum_union_inter (s₁:=giantSet n j a h∪relSet n j a) (s₂:=uniSet n j h)
    (f:=fun q : ℕ=>(q:ℝ)⁻¹)
  have u₂ := Finset.sum_union_inter (s₁:=giantSet n j a h) (s₂:=relSet n j a)
    (f:=fun q : ℕ=>(q:ℝ)⁻¹)
  have i₁ := non ((giantSet n j a h∪relSet n j a)∩uniSet n j h)
  have i₂ := non (giantSet n j a h∩relSet n j a)
  have mono := Finset.sum_le_sum_of_subset_of_nonneg (tall_cover n j a h)
    (f:=fun q : ℕ=>(q:ℝ)⁻¹) (fun q _ _=>inv_nonneg.mpr (Nat.cast_nonneg q))
  have eh : (∑q∈tallSet n j,(q:ℝ)⁻¹)≤H := by linarith
  have size : (2^(j/4))^4≤2^j := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨q,prime,odd,qle,out,tall⟩ := tall_of_saturated (tallSet n j) eh size big sat
  exact out (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨qle,prime⟩,odd,tall⟩)

/-- The harmonic mass that the giant tall primes of height `h` must exceed at a saturated
scale `j`. -/
noncomputable def giantBudget (K a h j : ℕ) : ℝ :=
  Real.log (Real.log (((2^(j/4) : ℕ):ℝ)+1))-2*Real.log (Real.log ((j:ℝ)+2))-6
    -Real.log ((K+4*a*(4*(a*3)+1)*K^2 : ℕ):ℝ)-Real.log ((K+h*K^2 : ℕ):ℝ)

/-- The budget satisfies the window inequality of `giantMass` at each scale. -/
theorem giantBudget_window (K a h j : ℕ) :
    Real.exp (2+(giantBudget K a h j+(2+Real.log ((K+4*a*(4*(a*3)+1)*K^2 : ℕ):ℝ))
      +(2+Real.log ((K+h*K^2 : ℕ):ℝ))))*(Real.log ((j:ℝ)+2))^2
      ≤ Real.log (((2^(j/4) : ℕ):ℝ)+1) := by
  have jn : (0:ℝ)≤j := Nat.cast_nonneg j
  have lpos : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith)
  have yone : (1:ℝ)≤((2^(j/4) : ℕ):ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have ypos : 0<Real.log (((2^(j/4) : ℕ):ℝ)+1) := Real.log_pos (by linarith)
  have eq : 2+(giantBudget K a h j+(2+Real.log ((K+4*a*(4*(a*3)+1)*K^2 : ℕ):ℝ))
      +(2+Real.log ((K+h*K^2 : ℕ):ℝ)))
      = Real.log (Real.log (((2^(j/4) : ℕ):ℝ)+1))-Real.log ((Real.log ((j:ℝ)+2))^2) := by
    unfold giantBudget
    rw [Real.log_pow]
    push_cast
    ring
  rw [eq,Real.exp_sub,Real.exp_log ypos,Real.exp_log (pow_pos lpos 2),
    div_mul_cancel₀ _ (pow_pos lpos 2).ne']

/-- In the frame of H2 of #52661: at each scale `j ≥ J` with `2^j ≤ m`, the giant tall
primes of height `h j` have harmonic mass at most `G j`. -/
def LightGiantH2 (a : ℕ) (h : ℕ→ℕ) (G : ℕ→ℝ) : Prop :=
  ∀ c : ℕ, ∃ J B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∀ j : ℕ, J ≤ j → 2^j ≤ m → (∑q∈giantSet n j a (h j),(q:ℝ)⁻¹) ≤ G j

/-- **The reduction of H2 of #52661 in the form of a harmonic mass.** The height `h` is a
free function of the scale. -/
theorem H2_of_sieve_matching_giantMass {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) {K a : ℕ}
    (kp : 1≤K) (ap : 0<a) (matching : MatchingBound K) (h : ℕ→ℕ)
    (light : LightGiantH2 a h (fun j=>giantBudget K a (h j) j)) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  obtain ⟨J₁,hJ₁⟩ := large_eventually K
  intro c D dp
  have dq : (0:ℝ)<(D:ℝ) := by exact_mod_cast dp
  obtain ⟨J,B,hl⟩ := light c
  obtain ⟨A,tail⟩ := unsaturatedTail cp sieve (ε:=(D:ℝ)⁻¹) (inv_pos.mpr dq)
  refine ⟨max A (2^(max J (max J₁ (4*(16^(max 16 (a*K)))^a)))),B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted nonempty mb far
  have lightn := hl n hn four U sub prod sorted nonempty mb far
  let P := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let R := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
  let m := (n.primeFactors\(R\U)).card
  let W := P.filter (fun p=>max A (2^(max J (max J₁ (4*(16^(max 16 (a*K)))^a))))<p ∧ p≤ m)
  change (∑p∈W,1/((p:ℚ)+1))≤1/(D:ℚ)
  apply (castBridge W D).mpr
  apply tail n hn W (fun p hp=>(Finset.mem_filter.mp hp).1)
  intro p hp
  obtain ⟨_,big,lim⟩ := Finset.mem_filter.mp hp
  have lt : 2^(max J (max J₁ (4*(16^(max 16 (a*K)))^a)))<p := (le_max_right _ _).trans_lt big
  have pz : p≠0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt lt)
  have pj : max J (max J₁ (4*(16^(max 16 (a*K)))^a))≤p.log2 := (Nat.le_log2 pz).mpr lt.le
  have below : 2^p.log2 ≤ m := (Nat.log2_self_le pz).trans lim
  have jJ : J≤p.log2 := (le_max_left _ _).trans pj
  have jL : J₁≤p.log2 := ((le_max_left _ _).trans (le_max_right _ _)).trans pj
  have jT : 4*(16^(max 16 (a*K)))^a≤p.log2 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans pj
  refine ⟨(le_max_left _ _).trans_lt big,fun sat=>?_⟩
  have large := hJ₁ p.log2 jL
  have matching' : ∀A⊆tallSet n p.log2,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀q∈A,fullEdge n q (f q)) → A.card≤K :=
    fun A subA f inj edges=>matching n hn four A
      (fun q hq=>Finset.mem_filter.mp (tall_source hn kp large (subA hq)).1) f inj edges
  have mass := giantMass (h:=h p.log2) hn kp ap large (thr_of_le kp large jT) matching'
    (giantBudget_window K a (h p.log2) p.log2) sat
  have bound := lightn p.log2 jJ below
  linarith

#print axioms giantMass
#print axioms giantBudget_window
#print axioms H2_of_sieve_matching_giantMass
end FableSaturatedSupply1052
