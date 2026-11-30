import FableSaturatedSupply1052Count
import Mathlib.NumberTheory.Chebyshev

/-! Harmonic mass of tall sources whose exponent divides a short lcm.
The full-order matching bound is an explicit hypothesis. -/
namespace Erdos1052.TallSmoothMass
open PrimitiveSmooth1052 FableSaturatedSupply1052

private theorem lcmBound (B : ℕ) : Nat.lcmUpto B≤2^(10*B) := by
  have psi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg B : (0:ℝ)≤B)
  rw [Chebyshev.psi_eq_log_lcmUpto] at psi
  have four : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [four] at psi
  have logle : Real.log (Nat.lcmUpto B) ≤ Real.log ((2:ℝ)^(10*B)) := by
    rw [Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (4:ℝ)≤8*Real.log 2 by linarith [Real.log_two_gt_d9])
      (Nat.cast_nonneg B)]
  exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.lcmUpto_pos _)) (by positivity)).mp logle

private theorem lcmMono {a b : ℕ} (h : a≤b) : Nat.lcmUpto a ∣ Nat.lcmUpto b := by
  apply Finset.lcm_dvd
  intro i hi
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2.trans h⟩)

theorem bandCount {n j K C b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (wp : 0<j/4) (S E : Finset ℕ) (sub : S⊆tallSet n j)
    (cap : E.card≤K) (closed : ∀p∈S,∀r,fullEdge n p r → r∈E)
    (small : ∀p∈S,p<2^(b+1) ∧ n.factorization p∣Nat.lcmUpto (C*p)) :
    (j/4)*S.card ≤ K*((1+20*C)*2^b) := by
  let B := C*2^(b+1)
  let w := j/4
  let u := (1+10*B)/w
  have bound : S.card≤u*K := by
    apply indexDivisorCount (L:=2*Nat.lcmUpto B) hn kp large S E sub cap closed
      (Nat.mul_pos (by decide) (Nat.lcmUpto_pos B))
    · intro p hp
      exact Nat.mul_dvd_mul_left 2 ((small p hp).2.trans
        (lcmMono (Nat.mul_le_mul_left C (small p hp).1.le)))
    · have prm : 1+10*B < w*(u+1) := by
        have := Nat.lt_mul_div_succ (1+10*B) wp
        omega
      calc
        2*Nat.lcmUpto B ≤ 2*2^(10*B) := Nat.mul_le_mul_left _ (lcmBound B)
        _ = 2^(1+10*B) := by rw [pow_add,pow_one]
        _ < (2^(j/4))^(u+1) := by rw [←pow_mul]; exact Nat.pow_lt_pow_right (by decide) prm
  have quo : u*w ≤ 1+10*B := Nat.div_mul_le_self .. 
  have one := Nat.one_le_two_pow (n:=b)
  have ar : 1+10*B ≤ (1+20*C)*2^b := by dsimp [B]; rw [pow_succ]; nlinarith
  change w*S.card≤_
  calc
    _ ≤ w*(u*K) := Nat.mul_le_mul_left _ bound
    _ = K*(u*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (quo.trans ar)

theorem coveredMass {n j K C : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (wp : 0<j/4) (S E : Finset ℕ) (sub : S⊆tallSet n j)
    (cap : E.card≤K) (closed : ∀p∈S,∀r,fullEdge n p r → r∈E)
    (smooth : ∀p∈S,n.factorization p∣Nat.lcmUpto (C*p)) :
    ∑p∈S,(p:ℝ)⁻¹ ≤ 2*K*(1+20*C) := by
  let w := j/4
  let band b := S.filter (fun p=>p.log2=b)
  have maps (p : ℕ) (hp : p∈S) : p.log2 ∈ Finset.range (w+1) := by
    have le := (tall_prime (sub hp)).2.2
    apply Finset.mem_range.mpr
    by_contra! bad
    have h := (Nat.le_log2 (tall_prime (sub hp)).1.ne_zero).mp bad
    change p≤2^w at le
    rw [pow_succ] at h
    have := Nat.one_le_two_pow (n:=w)
    omega
  have part (b : ℕ) (_ : b∈Finset.range (w+1)) :
      (∑p∈band b,(p:ℝ)⁻¹) ≤ K*(1+20*(C:ℝ))/w := by
    have bs : band b⊆S := Finset.filter_subset _ _
    have count := bandCount (b:=b) hn kp large wp (band b) E (bs.trans sub) cap
      (fun p hp=>closed p (bs hp)) (fun p hp=>by
        obtain ⟨pm,h⟩ := Finset.mem_filter.mp hp
        exact ⟨by rw [←h]; exact Nat.lt_log2_self,smooth p pm⟩)
    have point (p : ℕ) (hp : p∈band b) : (p:ℝ)⁻¹≤((2:ℝ)^b)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast (Finset.mem_filter.mp hp).2 ▸ Nat.log2_self_le (tall_prime (sub (bs hp))).1.ne_zero
    have sum := Finset.sum_le_sum point
    simp only [Finset.sum_const,nsmul_eq_mul] at sum
    apply sum.trans
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr wp)).mpr
    have ct : (w:ℝ)*(band b).card ≤ K*((1+20*(C:ℝ))*2^b) := by exact_mod_cast count
    linarith only [ct]
  have sum := Finset.sum_le_sum part
  change (∑b∈Finset.range (w+1),∑p∈S.filter (fun p=>p.log2=b),(p:ℝ)⁻¹)≤_ at sum
  rw [Finset.sum_fiberwise_of_maps_to maps,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  apply sum.trans
  have pos : (0:ℝ)<w := Nat.cast_pos.mpr wp
  rw [Nat.cast_add,Nat.cast_one,mul_div_assoc',div_le_iff₀ pos]
  have c : (0:ℝ)≤K*(1+20*(C:ℝ)) := by positivity
  have we : (1:ℝ)≤w := by exact_mod_cast wp
  nlinarith [mul_le_mul_of_nonneg_right we c]

theorem coveredProfile {n j K v : ℕ} (C : ℕ→ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (wp : 0<j/4) (S E : Finset ℕ) (sub : S⊆tallSet n j)
    (cap : E.card≤K) (closed : ∀p∈S,∀r,fullEdge n p r → r∈E)
    (window : ∀p∈S,p.log2≤v)
    (smooth : ∀p∈S,n.factorization p∣Nat.lcmUpto (C p.log2*p)) :
    ∑p∈S,(p:ℝ)⁻¹ ≤ ∑b∈Finset.range (v+1),(K*(1+20*(C b:ℝ))/(j/4:ℕ)) := by
  let w := j/4
  let band b := S.filter (fun p=>p.log2=b)
  have maps (p : ℕ) (hp : p∈S) : p.log2 ∈ Finset.range (v+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (window p hp))
  have part (b : ℕ) (_ : b∈Finset.range (v+1)) :
      (∑p∈band b,(p:ℝ)⁻¹) ≤ K*(1+20*(C b:ℝ))/w := by
    have bs : band b⊆S := Finset.filter_subset _ _
    have count := bandCount (b:=b) hn kp large wp (band b) E (bs.trans sub) cap
      (fun p hp=>closed p (bs hp)) (fun p hp=>by
        obtain ⟨pm,h⟩ := Finset.mem_filter.mp hp
        exact ⟨by rw [←h]; exact Nat.lt_log2_self,by simpa only [h] using smooth p pm⟩)
    have point (p : ℕ) (hp : p∈band b) : (p:ℝ)⁻¹≤((2:ℝ)^b)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast (Finset.mem_filter.mp hp).2 ▸ Nat.log2_self_le (tall_prime (sub (bs hp))).1.ne_zero
    have sum := Finset.sum_le_sum point
    simp only [Finset.sum_const,nsmul_eq_mul] at sum
    apply sum.trans
    rw [←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr wp)).mpr
    have ct : (w:ℝ)*(band b).card ≤ K*((1+20*(C b:ℝ))*2^b) := by exact_mod_cast count
    linarith only [ct]
  have sum := Finset.sum_le_sum part
  change (∑b∈Finset.range (v+1),∑p∈S.filter (fun p=>p.log2=b),(p:ℝ)⁻¹)≤_ at sum
  rwa [Finset.sum_fiberwise_of_maps_to maps] at sum

/-- Discarding at most K exceptional sources yields the matching version. -/
theorem matchedProfile {n j K v : ℕ} (C : ℕ→ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (wp : 0<j/4) (S : Finset ℕ) (sub : S⊆tallSet n j)
    (matching : ∀A⊆S,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (window : ∀p∈S,p.log2≤v) (smooth : ∀p∈S,n.factorization p∣Nat.lcmUpto (C p.log2*p)) :
    ∑p∈S,(p:ℝ)⁻¹ ≤ K+∑b∈Finset.range (v+1),(K*(1+20*(C b:ℝ))/(j/4:ℕ)) := by
  classical
  obtain ⟨A,inc,E,ka,ke,cover⟩ := matchingCover matching
  have ss : S\A⊆S := Finset.sdiff_subset
  have rest := coveredProfile C hn kp large wp (S\A) E (ss.trans sub) ke cover
    (fun p hp=>window p (ss hp)) (fun p hp=>smooth p (ss hp))
  have small : ∑p∈A,(p:ℝ)⁻¹ ≤ K := by
    have each (p : ℕ) (hp : p∈A) : (p:ℝ)⁻¹≤1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (tall_prime (sub (inc hp))).1.one_le)
    have h := Finset.sum_le_sum each
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h
    exact h.trans (by exact_mod_cast ka)
  have split := Finset.sum_sdiff inc (f:=fun p : ℕ=>(p:ℝ)⁻¹)
  linarith only [small,rest,split]

/-- In a subwindow of v+1 dyadic bands the allowed prime powers can grow
as the ratio of the scale to the number of bands. The mass bound stays fixed. -/
theorem shortWindow {n j K v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (kp : 1≤K)
    (large : Large K j) (wp : 0<j/4) (width : v≤j/4) (S : Finset ℕ) (sub : S⊆tallSet n j)
    (matching : ∀A⊆S,∀f : ℕ→ℕ,Set.InjOn f (A:Set ℕ) → (∀p∈A,fullEdge n p (f p)) → A.card≤K)
    (window : ∀p∈S,p.log2≤v)
    (smooth : ∀p∈S,n.factorization p∣Nat.lcmUpto ((j/4/(v+1))*p)) :
    ∑p∈S,(p:ℝ)⁻¹ ≤ 23*K := by
  let w := j/4
  let C := w/(v+1)
  have h := matchedProfile (fun _=>C) hn kp large wp S sub matching window smooth
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  apply h.trans
  have e : C*(v+1)≤w := Nat.div_mul_le_self .. 
  have er : (C:ℝ)*((v:ℝ)+1)≤w := by exact_mod_cast e
  have wr : (0:ℝ)<w := by exact_mod_cast wp
  have vr : (v:ℝ)+1≤2*w := by exact_mod_cast (show v+1≤2*w by omega)
  change (K:ℝ)+(↑(v+1))*(K*(1+20*(C:ℝ))/w)≤23*K
  rw [Nat.cast_add,Nat.cast_one,mul_div_assoc',←le_sub_iff_add_le']
  apply (div_le_iff₀ wr).mpr
  nlinarith [mul_le_mul_of_nonneg_left er (Nat.cast_nonneg K),
    mul_le_mul_of_nonneg_left vr (Nat.cast_nonneg K)]

#print axioms shortWindow
#print axioms matchedProfile
#print axioms bandCount
#print axioms coveredMass
end Erdos1052.TallSmoothMass
