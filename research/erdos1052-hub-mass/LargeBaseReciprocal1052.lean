import MixedScaleTail1052

/-! Uniform reciprocal bounds when a repeated base exceeds the square of its own exponent. -/
namespace Erdos1052.LargeBaseTail
open PrimitiveSmooth1052 Erdos1052.MixedBox

private theorem margin (t : ℕ) (lt : 64≤t) : 4*(16*(2*t+4)*t+1)^2 ≤ 2^t := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le lt
  clear lt
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show 64+(z+1)=(64+z)+1 by omega,pow_succ (2:ℕ)]
    apply le_trans _ (Nat.mul_le_mul_right 2 ih)
    ring_nf
    omega


theorem largeIndex {e J : ℕ} (big : 4^(max 64 J) ≤ e) :
    2*(2*((8*(Nat.log 2 (2*e)+1)*J)*(2*1))+1)^2 ≤ e := by
  let t := Nat.log 4 e
  have lower : max 64 J ≤ t := Nat.le_log_of_pow_le (by decide) big
  have epos : 0<e := (pow_pos (by decide : 0<4) _).trans_le big
  have below : 4^t ≤ e := Nat.pow_log_le_self 4 epos.ne'
  have upper := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1<4) e) (by decide : 0<2)
  have eq : 2 * 4^(t+1) = 2^(2*(t+1)+1) := by rw [pow_succ' (2:ℕ) (2*(t+1)),pow_mul (2:ℕ) 2 (t+1)]; norm_num
  change 2*e < 2*4^(t+1) at upper
  rw [eq] at upper
  have lg := Nat.log_lt_of_lt_pow (show 2*e≠0 by omega) upper
  have lt : 64≤t := (le_max_left ..).trans lower
  have jt : J≤t := (le_max_right ..).trans lower
  let b := 16*(2*t+4)*t+1
  have h₀ : 16*(Nat.log 2 (2*e)+1)*J ≤ 16*(2*t+4)*t :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) jt
  have bound : 2*((8*(Nat.log 2 (2*e)+1)*J)*(2*1))+1 ≤ 2*b := by
    dsimp [b]; nlinarith only [h₀]
  have bmargin : 4*b^2 ≤ 2^t := margin t lt
  have exp : 2 ≤ 2^t := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t by omega))
  apply le_trans _ below
  calc
    _ ≤ 2*(2*b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)
    _ = 2*(4*b^2) := by ring
    _ ≤ 2*(2^t) := Nat.mul_le_mul_left _ bmargin
    _ ≤ 2^t*2^t := Nat.mul_le_mul_right _ exp
    _ = 4^t := by rw [←Nat.mul_pow]

private theorem shiftedSquare (S : Finset ℕ) {Y : ℕ} (yp : 0<Y) :
    (∑i∈S,(((Y:ℝ)+i)^2)⁻¹) ≤ 2/(Y:ℝ) := by
  classical
  let h (i : ℕ) : ℝ := ((Y:ℝ)+i)⁻¹
  let g (i : ℕ) : ℝ := h i-h (i+1)
  have yr : 1 ≤ (Y:ℝ) := by exact_mod_cast yp
  have point (i : ℕ) : (((Y:ℝ)+i)^2)⁻¹ ≤ 2*g i := by
    dsimp [g,h]
    push_cast
    have x : 1 ≤ (Y:ℝ)+i := by linarith [Nat.cast_nonneg (α:=ℝ) i]
    have y : (0:ℝ)<Y+(i+1:ℝ) := by positivity
    have z : (0:ℝ)<Y+i := by positivity
    field_simp
    nlinarith
  let m := S.sup id+1
  have sub : S⊆Finset.range m := fun i hi=>Finset.mem_range.mpr (by
    have b : i≤S.sup id:=Finset.le_sup (f:=id) hi
    dsimp [m]; omega)
  have bnd := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>show 0≤g i by
    have bound := point i
    have nn : 0≤(((Y:ℝ)+i)^2)⁻¹ := by positivity
    linarith)
  have eq : (∑i∈Finset.range m,g i)=h 0-h m := Finset.sum_range_sub' h m
  rw [eq] at bnd
  have zero : h 0=(Y:ℝ)⁻¹ := by simp [h]
  have non : 0≤h m := by dsimp [h]; positivity
  have v := Finset.sum_le_sum (s:=S) (fun i _=>point i)
  rw [←Finset.mul_sum] at v
  rw [zero] at bnd
  rw [div_eq_mul_inv]
  linarith

theorem largeBaseTail {n J Y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P E : Finset ℕ) (mem : P⊆repeatedSources n) (cap : E.card≤J)
    (closed : ∀p∈P, ∀r,fullEdge n p r → r∈E) (yp : 0<Y)
    (source : ∀p∈P, 4^(max 64 J)≤n.factorization p ∧ (n.factorization p)^2≤p ∧ Y^2≤p) :
    (∑p∈P,(p:ℝ)⁻¹) ≤ 16*(E.card:ℝ)/Y := by
  classical
  let f (p : ℕ) := n.factorization p
  let S := P.image f
  have fiber (e : ℕ) (he : e∈S) : (∑p∈P.filter (fun p=>f p=e),(p:ℝ)⁻¹) ≤
      (8*(E.card:ℝ))*(((Y:ℝ)+e)^2)⁻¹ := by
    let Q := P.filter (fun p=>f p=e)
    have sub : Q⊆P := Finset.filter_subset ..
    have eqn (p : ℕ) (hp : p∈Q) : n.factorization p=e := (Finset.mem_filter.mp hp).2
    obtain ⟨p₀,hp₀,eq₀⟩ := Finset.mem_image.mp he
    have big : 4^(max 64 J)≤e := eq₀ ▸ (source p₀ hp₀).1
    let B := max Y e
    have bpos : 0<B := yp.trans_le (le_max_left ..)
    have bound := sharedDivisorTail (J:=J) (U:=e) (R:=1) hn (by decide) Q E (sub.trans mem) cap
      (fun p hp=>closed p (sub hp)) (fun p hp=>(eqn p hp).le)
      (fun p hp q hq=>by rw [eqn p hp,eqn q hq,one_mul])
      (fun p hp q hq _=>by rw [eqn p hp,eqn q hq,Nat.gcd_self]; exact largeIndex big)
      (show 0 < B^2 from pow_pos bpos _) (by
        intro p hp
        obtain ⟨_,ex,cut⟩:=source p (sub hp)
        rw [eqn p hp] at ex
        rcases le_total Y e with h|h
        · simpa [B,max_eq_right h] using ex
        · simpa [B,max_eq_left h] using cut)
    have yb : (Y:ℝ) ≤ B := by exact_mod_cast (le_max_left Y e)
    have eb : (e:ℝ) ≤ B := by exact_mod_cast (le_max_right Y e)
    have left : 0<(B:ℝ)^2 := by positivity
    have right : 0<((Y:ℝ)+e)^2 := by positivity
    have sq : ((Y:ℝ)+e)^2 ≤ 4*(B:ℝ)^2 := by
      have := pow_le_pow_left₀ (by positivity : 0≤(Y:ℝ)+e) (show (Y:ℝ)+e≤2*B by linarith) 2
      nlinarith only [this]
    push_cast at bound
    apply bound.trans
    rw [←div_eq_mul_inv,div_le_div_iff₀ left right]
    nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤2*(E.card:ℝ) by positivity)]
  have total := Finset.sum_le_sum fiber
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem f hp),←Finset.mul_sum] at total
  exact total.trans ((mul_le_mul_of_nonneg_left (shiftedSquare S yp) (by positivity : 0≤8*(E.card:ℝ))).trans_eq (by ring))

#print axioms largeBaseTail
end Erdos1052.LargeBaseTail