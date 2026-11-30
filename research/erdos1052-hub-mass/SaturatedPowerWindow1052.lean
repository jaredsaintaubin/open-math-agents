import TallSmoothMass1052
import FableSaturatedSupply1052Mass

/-! Conditional on a bound for the full-order matchings, saturation in a short
window forces positive reciprocal mass on exponents with a large prime power. -/
namespace Erdos1052.TallSmoothMass
open PrimitiveSmooth1052 FableSaturatedSupply1052 FableSieveTail1052

theorem existsPower {e M : ℕ} (ep : 0<e) (no : ¬ e∣Nat.lcmUpto M) :
    ∃ l h : ℕ, l.Prime ∧ M<l^(h+1) ∧ l^(h+1)∣e := by
  by_contra! deny
  apply no
  apply (Nat.factorization_le_iff_dvd ep.ne' (Nat.lcmUpto_ne_zero _)).mp
  intro l
  by_cases lp : l.Prime
  · let k := e.factorization l
    change k≤_
    by_cases zero : k=0
    · omega
    obtain ⟨h,hk⟩ := Nat.exists_eq_succ_of_ne_zero zero
    change k=h+1 at hk
    have dv : l^k∣e := Nat.ordProj_dvd .. 
    have le : l^k≤M := by
      by_contra! lt
      exact deny l h lp (by simpa only [←hk] using lt) (by simpa only [←hk] using dv)
    rw [Nat.factorization_lcmUpto _ lp]
    exact Nat.le_log_of_pow_le lp.one_lt le
  · simp [Nat.factorization_eq_zero_of_not_prime _ lp]

def windowSet (n j v : ℕ) := (tallSet n j).filter (fun q=>q≤2^v)
def roughSet (n j v : ℕ) := (windowSet n j v).filter
  (fun q=>¬n.factorization q∣Nat.lcmUpto ((j/4/(v+1))*q))

theorem windowPowerMass {n j v K : ℕ} {H : ℝ} (hn : Erdos1052.IsUnitaryPerfect n)
    (kp : 1≤K) (large : Large K j) (wp : 0<j/4) (width : v≤j/4)
    (matching : ∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀q∈A,fullEdge n q (f q)) → A.card≤K)
    (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^v:ℕ):ℝ)+1))
    (sat : Saturated n j) :
    H < 23*K + ∑q∈roughSet n j v,(q:ℝ)⁻¹ := by
  let T := windowSet n j v
  let S := T.filter (fun q=>n.factorization q∣Nat.lcmUpto ((j/4/(v+1))*q))
  have sub : S⊆tallSet n j := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have lim := shortWindow hn kp large wp width S sub
    (fun A inA f inj edges=>matching A (inA.trans sub) f inj edges)
    (fun p hp=>by
      have ht := (Finset.mem_filter.mp hp).1
      have le := (Finset.mem_filter.mp ht).2
      by_contra! bad
      have hh := (Nat.le_log2 (tall_prime (sub hp)).1.ne_zero).mp (show v+1≤p.log2 by omega)
      rw [pow_succ] at hh
      have := Nat.one_le_two_pow (n:=v)
      omega) (fun p hp=>(Finset.mem_filter.mp hp).2)
  have mass : H < ∑q∈T,(q:ℝ)⁻¹ := by
    by_contra! low
    have sz : (2^v)^4≤(2:ℕ)^j := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨q,qp,q2,le,out,hit⟩ := tall_of_saturated T low sz big sat
    have window := Nat.pow_le_pow_right (by decide : 0<2) width
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨le.trans window,qp⟩,q2,hit⟩,le⟩)
  have split := Finset.sum_filter_add_sum_filter_not T (fun q=>n.factorization q∣Nat.lcmUpto ((j/4/(v+1))*q))
    (fun q : ℕ=>(q:ℝ)⁻¹)
  change (∑q∈S,(q:ℝ)⁻¹)+(∑q∈roughSet n j v,(q:ℝ)⁻¹)=_ at split
  linarith only [mass,lim,split]

theorem roughPrimePower {n j v q : ℕ} (hq : q∈roughSet n j v) :
    ∃ l h : ℕ, l.Prime ∧ (j/4/(v+1))*q<l^(h+1) ∧ l^(h+1)∣n.factorization q := by
  obtain ⟨w,no⟩ := Finset.mem_filter.mp hq
  have hit := (Finset.mem_filter.mp (Finset.mem_filter.mp w).1).2.2
  have ep : 0<n.factorization q := by
    by_contra! z
    rw [show n.factorization q=0 by omega,mul_zero,zero_mul] at hit
    exact Nat.not_lt_zero _ hit
  exact existsPower ep no

/-- At sufficiently large scales the square-root subwindow is wide enough
for any fixed harmonic mass, and its dilation exceeds any fixed constant. -/
theorem sqrtWindowEventually (H : ℝ) (D : ℕ) : ∃J : ℕ,∀j : ℕ,J≤j →
    let w := j/4
    let v := Nat.sqrt w
    0<w ∧ v≤w ∧ D≤w/(v+1) ∧
      Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log (((2^v:ℕ):ℝ)+1) := by
  let T := Nat.ceil (4*Real.exp (2+H))
  obtain ⟨L,lim⟩ := window_eventually T
  let m := max (D+2) (L+1)
  refine ⟨4*(m*m),?_⟩
  intro j hj
  let w := j/4
  let v := Nat.sqrt w
  have mm : m*m≤w := by dsimp [w]; omega
  have ms : m≤v := Nat.le_sqrt.mpr mm
  have dl := le_max_left (D+2) (L+1)
  have ll := le_max_right (D+2) (L+1)
  change D+2 ≤ m at dl
  change L+1 ≤ m at ll
  have s₁ : v*v≤w := Nat.sqrt_le _
  have s₂ : w<(v+1)*(v+1) := Nat.lt_succ_sqrt _
  have vg : 1≤v := by omega
  have vw : v≤w := by nlinarith [Nat.mul_le_mul_left v vg]
  have dil : D≤w/(v+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have a := Nat.mul_le_mul_right (v+1) (show D+1≤v by omega)
    nlinarith)
  refine ⟨by omega,vw,dil,?_⟩
  have jj : j≤4*w+3 := by dsimp [w]; omega
  have base : j+2≤(4*v+2)^2 := by nlinarith
  have br : (j:ℝ)+2 ≤ (4*(v:ℝ)+2)^2 := by exact_mod_cast base
  have logle := Real.log_le_log (by positivity : 0<(j:ℝ)+2) br
  rw [Real.log_pow] at logle
  have a : 0≤Real.log ((j:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have logSq := pow_le_pow_left₀ a logle 2
  have z := lim (4*v) (by omega)
  rw [show 4*v/4=v by omega] at z
  push_cast at z
  have ceil : 4*Real.exp (2+H)≤(T:ℝ) := Nat.le_ceil _
  have e4 : 1≤Real.exp 4 := Real.one_le_exp (by norm_num)
  have scale : 4*Real.exp (2+H) ≤ Real.exp 4*T :=
    ceil.trans (le_mul_of_one_le_left (Nat.cast_nonneg T) e4)
  calc
    _ ≤ Real.exp (2+H)*(2*Real.log (4*(v:ℝ)+2))^2 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast logSq) (Real.exp_pos _).le
    _ = (4*Real.exp (2+H))*(Real.log (4*(v:ℝ)+2))^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right scale (sq_nonneg _)).trans (by exact_mod_cast z)

/-- At arbitrarily large saturated scales the harmonic mass in this subwindow
must diverge. The underlying matching bound is still an explicit premise. -/
theorem escapingMass (K D : ℕ) (kp : 1≤K) (H : ℝ) : ∃J : ℕ,∀n j : ℕ,J≤j →
    Erdos1052.IsUnitaryPerfect n →
    (∀A⊆tallSet n j,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) →
      (∀q∈A,fullEdge n q (f q)) → A.card≤K) →
    Saturated n j →
    let v := Nat.sqrt (j/4)
    D≤j/4/(v+1) ∧ H<∑q∈roughSet n j v,(q:ℝ)⁻¹ := by
  obtain ⟨J₁,h₁⟩ := large_eventually K
  obtain ⟨J₂,h₂⟩ := sqrtWindowEventually (23*K+H) D
  refine ⟨max J₁ J₂,?_⟩
  intro n j hj hn mt sat
  obtain ⟨wp,width,dil,big⟩ := h₂ j ((le_max_right ..).trans hj)
  have low := windowPowerMass hn kp (h₁ j ((le_max_left ..).trans hj)) wp width mt big sat
  exact ⟨dil,by linarith only [low]⟩

#print axioms escapingMass
#print axioms windowPowerMass
#print axioms roughPrimePower
end Erdos1052.TallSmoothMass
