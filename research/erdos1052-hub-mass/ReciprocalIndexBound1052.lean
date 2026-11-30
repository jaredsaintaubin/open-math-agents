import Mathlib

/-! Polynomially many primes of each index t and a lower bound for their
sizes give a uniform reciprocal estimate, including for finite moving sets. -/
namespace PrimitiveSmooth1052

theorem squareRecipSum (S : Finset ℕ) : (∑t∈S,(((t:ℝ)+1)^2)⁻¹)≤2 := by
  classical
  let h (i : ℕ):ℝ:=((i:ℝ)+1)⁻¹
  let g (i : ℕ):ℝ:=h i-h (i+1)
  have pos (i : ℕ) : 0≤g i := by
    apply sub_nonneg.mpr
    apply inv_anti₀ (by positivity : (0:ℝ)< i+1)
    push_cast
    linarith
  have point (t : ℕ) : (((t:ℝ)+1)^2)⁻¹ ≤ 2*g t := by
    dsimp [g,h]
    push_cast
    have p : 0<(t:ℝ)+1 := by positivity
    have q : 0<(t:ℝ)+1+1 := by positivity
    field_simp
    nlinarith [sq_nonneg (t:ℝ),Nat.cast_nonneg (α:=ℝ) t]
  let m:=S.sup id+1
  have sub : S⊆Finset.range m := fun t ht=>Finset.mem_range.mpr (by
    have a : t≤S.sup id:=Finset.le_sup (f:=id) ht
    dsimp [m]; omega)
  have bound:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>pos i)
  have eq : (∑i∈Finset.range m,g i)=h 0-h m := Finset.sum_range_sub' h m
  rw [eq] at bound
  have zero : h 0=1 := by simp [h]
  have non : 0≤h m := by dsimp [h]; positivity
  have v:=Finset.sum_le_sum (s:=S) (fun t _=>point t)
  rw [←Finset.mul_sum] at v
  linarith

theorem reciprocalByIndex (P : Finset ℕ) (f : ℕ→ℕ) (A b u : ℕ) (up : 0<u)
    (count : ∀t : ℕ,(P.filter (fun p=>f p=t)).card≤A*(t+1)^b)
    (large : ∀p∈P,u^2≤p ∧ (f p+1)^(2*(b+2))≤p) :
    (∑p∈P,(p:ℝ)⁻¹) ≤ 2*(A:ℝ)/u := by
  classical
  let S:=P.image f
  have divide (t : ℕ) : (∑p∈P.filter (fun p=>f p=t),(p:ℝ)⁻¹) ≤
      ((A:ℝ)/u)*(((t:ℝ)+1)^2)⁻¹ := by
    let F:=P.filter (fun p=>f p=t)
    let k:=(t+1)^(b+2)
    have kp : 0<k := by dsimp [k]; positivity
    have point (p : ℕ) (hf:p∈F) : (p:ℝ)⁻¹ ≤ ((u:ℝ)*k)⁻¹ := by
      obtain ⟨pm,eq⟩:=Finset.mem_filter.mp hf
      obtain ⟨u2,big⟩:=large p pm
      rw [eq,Nat.mul_comm 2 _,pow_mul] at big
      change k^2≤p at big
      have prod : u*k≤p := by
        rcases le_total u k with h|h
        · calc u*k ≤ k*k := Nat.mul_le_mul_right k h
               _ ≤ p := by simpa [pow_two] using big
        · calc u*k ≤ u*u := Nat.mul_le_mul_left u h
               _ ≤ p := by simpa [pow_two] using u2
      apply inv_anti₀ (mul_pos (Nat.cast_pos.mpr up) (Nat.cast_pos.mpr kp))
      exact_mod_cast prod
    have size : (F.card:ℝ)≤(A:ℝ)*((t:ℝ)+1)^b := by exact_mod_cast count t
    have upper:=Finset.sum_le_sum point
    rw [Finset.sum_const,nsmul_eq_mul] at upper
    apply upper.trans
    calc
      _ ≤ ((A:ℝ)*((t:ℝ)+1)^b)*((u:ℝ)*k)⁻¹ := mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by
        dsimp [k]
        push_cast
        have a : (u:ℝ)≠0 := (Nat.cast_pos.mpr up).ne'
        have h : (t:ℝ)+1≠0 := by positivity
        rw [pow_add]
        field_simp
  have grouping:=Finset.sum_fiberwise_of_maps_to (g:=f) (s:=P) (t:=S)
    (fun p hp=>Finset.mem_image.mpr ⟨p,hp,rfl⟩) (fun p : ℕ=>(p:ℝ)⁻¹)
  have total:=Finset.sum_le_sum (s:=S) (fun t _=>divide t)
  rw [grouping,←Finset.mul_sum] at total
  exact total.trans ((mul_le_mul_of_nonneg_left (squareRecipSum S) (by positivity : 0≤(A:ℝ)/u)).trans_eq (by ring))

#print axioms squareRecipSum
#print axioms reciprocalByIndex
end PrimitiveSmooth1052