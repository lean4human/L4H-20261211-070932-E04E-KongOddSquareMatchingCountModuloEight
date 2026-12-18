import OddGridAllHoles

namespace OddGrid

open Matrix

theorem commute_with_channel {R : Type*} [Ring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (h : Commute X (pathMatrix R n)) :
    ∀ j, Commute X (pathChannel R n j) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact Commute.one_right _
  | one => exact h
  | more j h0 h1 => exact (h.mul_right h1).sub_right h0

theorem channel_cyclic {R : Type*} [Ring R] {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) R}
    (hX : Commute X (pathMatrix R n)) (hY : Commute Y (pathMatrix R n))
    (h0 : X*ᵥ(basisAt R n 0)=Y*ᵥ(basisAt R n 0)) : X=Y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← basisAt_eq_single R j.isLt,← channel_at_start R n j.val j.isLt,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,(commute_with_channel X hX j.val).eq,
    (commute_with_channel Y hY j.val).eq,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,h0]

end OddGrid

namespace OddGrid

open Matrix Finset

theorem sum_channels_action {R : Type*} [Ring R] (n : ℕ) (s : Finset (Fin n))
    (v : Fin n → R) :
    (∑ j ∈ s, v j • pathChannel R n j.val)*ᵥ(basisAt R n 0) =
      ∑ j ∈ s, v j • basisAt R n j.val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,add_mulVec,smul_mulVec,
      channel_at_start R n j.val j.isLt,ih]

theorem channels_expand {R : Type*} [CommRing R] (n : ℕ)
    (X : Matrix (Fin n) (Fin n) R) (hx : Commute X (pathMatrix R n)) :
    X = ∑ j : Fin n, (X*ᵥ(basisAt R n 0)) j • pathChannel R n j.val := by
  classical
  let v := X*ᵥ(basisAt R n 0)
  let F := ∑ j : Fin n, v j • pathChannel R n j.val
  have hf : Commute F (pathMatrix R n) := by
    apply (Commute.sum_right _ _ _ (fun j _ => (channel_commute R n j.val).smul_right (v j))).symm
  have h0 : F*ᵥ(basisAt R n 0)=v := by
    unfold F
    rw [sum_channels_action]
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basisAt]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hn : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      simp [hn]
    · simp
  exact channel_cyclic hx hf h0.symm

theorem parity_coefficients {R : Type*} [Ring R] {n : ℕ} (hpos : 0<n)
    (X : Matrix (Fin n) (Fin n) R) (c : ℕ)
    (hx : ∀ i j, (i.val+j.val)%2≠c%2 → X i j=0)
    (i : Fin n) (hi : i.val%2≠c%2) : (X*ᵥ(basisAt R n 0)) i=0 := by
  rw [basisAt_eq_single R hpos,Matrix.mulVec_single_one,Matrix.col_apply]
  exact hx i ⟨0,hpos⟩ (by simpa using hi)

end OddGrid

namespace OddGrid

open Matrix

def channelSupport (n t i j : ℕ) : Prop :=
  i ≤ j+t ∧ j ≤ i+t ∧ t ≤ i+j ∧ t+i+j+2 ≤ 2*n ∧ (i+j)%2=t%2

instance (n t i j : ℕ) : Decidable (channelSupport n t i j) := by
  unfold channelSupport
  infer_instance

theorem channel_entry_formula (n t : ℕ) (ht : t<n) (i j : Fin n) :
    pathChannel ℤ n t i j = if channelSupport n t i.val j.val then 1 else 0 := by
  induction t using Nat.twoStepInduction generalizing i with
  | zero =>
    have hi := i.isLt
    have hj := j.isLt
    simp only [pathChannel, Matrix.one_apply, Fin.ext_iff, channelSupport]
    split_ifs <;> first | rfl | omega
  | one =>
    have hi := i.isLt
    have hj := j.isLt
    simp only [pathChannel, pathMatrix, channelSupport]
    split_ifs <;> first | rfl | omega
  | more s ih₀ ih₁ =>
    have hi := i.isLt
    have hj := j.isLt
    rw [pathChannel, Matrix.sub_apply, path_mul_entry]
    have hs : s < n := by omega
    have hs₁ : s+1 < n := by omega
    rw [ih₀ hs i]
    simp only [ih₁ hs₁, channelSupport]
    split_ifs <;> omega

end OddGrid

namespace OddGrid

open Matrix

theorem channel_entry_diagonal (k j : ℕ) (hj : j ≤ k) (i : Fin (2*k+1)) :
    pathChannel ℤ (2*k+1) (2*j) i i = if j ≤ i.val ∧ j+i.val ≤ 2*k then 1 else 0 := by
  rw [channel_entry_formula _ _ (by omega)]
  unfold channelSupport
  split_ifs <;> first | rfl | omega

theorem adjacent_odd_channel_diagonal (k : ℕ) (j : Fin k) (i : Fin (2*k+1)) :
    (((pathMatrix ℤ (2*k+1)) * pathChannel ℤ (2*k+1) (2*j.val+1)) i i : ZMod 2) =
      if i.val=j.val ∨ i.val+j.val=2*k then 1 else 0 := by
  have hlt := j.isLt
  have hh : pathMatrix ℤ (2*k+1) * pathChannel ℤ (2*k+1) (2*j.val+1) =
      pathChannel ℤ (2*k+1) (2*(j.val+1)) + pathChannel ℤ (2*k+1) (2*j.val) := by
    rw [show 2*(j.val+1)=2*j.val+2 by omega, pathChannel, sub_add_cancel]
  rw [hh, Matrix.add_apply, channel_entry_diagonal k (j.val+1) (by omega),
    channel_entry_diagonal k j.val (by omega)]
  split_ifs <;> first | decide | omega

end OddGrid

namespace OddGrid

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axisDiagonal (axis : ι → Bool) : Matrix ι ι ℤ :=
  diagonal fun j => if axis j then 1 else 0

/-- In a signed reflection split, the axis rows come in a positive and a
negative block. The two off-axis restrictions are equal. -/
theorem reflection_block_det (axis : ι → Bool) (X Y : Matrix ι ι ℤ)
    (hc : (1 - axisDiagonal axis) * X = (1 - axisDiagonal axis) * Y) :
    let P := axisDiagonal axis
    let M := fromBlocks X (P * X) (-P * Y) Y
    M.det.natAbs = 2^((Finset.univ.filter fun j => axis j = true).card) *
      X.det.natAbs * Y.det.natAbs := by
  classical
  dsimp only
  let P := axisDiagonal axis
  let Q : Matrix ι ι ℤ := 1 - P
  let M := fromBlocks X (P * X) (-P * Y) Y
  let H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 1 (-1)
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 Q Q (-1)
  let off := (Finset.univ.filter fun j => axis j = false)
  let on := (Finset.univ.filter fun j => axis j = true)
  change Q * X = Q * Y at hc
  have hQ : Q = diagonal (fun j => if axis j then (0 : ℤ) else 1) := by
    ext i j
    by_cases h : i=j
    · subst j
      cases ha : axis i <;> simp [Q, P, axisDiagonal, Matrix.sub_apply, ha]
    · simp [Q, P, axisDiagonal, Matrix.sub_apply, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  have hQQ : Q * Q = Q := by
    rw [hQ, diagonal_mul_diagonal]
    congr 1
    funext j
    cases axis j <;> simp
  have hQP : Q * P = 0 := by
    rw [hQ]
    unfold P axisDiagonal
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      cases axis i <;> simp
    · simp [Matrix.diagonal_apply_ne _ h]
  have hsum : P + Q = 1 := by dsimp [Q]; abel
  have hprod : R * M * H = fromBlocks ((2:ℤ) • X) 0 0 ((2:ℤ) • Y) := by
    have hMH : M * H = fromBlocks ((1 + P) * X) (Q * X) (Q * Y) (-((1 + P) * Y)) := by
      simp only [M, H, fromBlocks_multiply, mul_one, mul_neg, neg_mul]
      congr 1 <;> simp [Q, add_mul, sub_mul, add_comm, neg_add, sub_eq_add_neg]
    rw [Matrix.mul_assoc, hMH]
    simp only [R, fromBlocks_multiply, one_mul, neg_one_mul, mul_neg, neg_neg,
      ← Matrix.mul_assoc, hQQ, mul_add, hQP, add_zero]
    have hYX : Q * Y = Q * X := hc.symm
    have hPX : (1 + P) * X + Q * X = (2:ℤ) • X := by
      rw [← add_mul, add_assoc, hsum, add_mul, one_mul, two_smul]
    have hPY : (1 + P) * Y + Q * Y = (2:ℤ) • Y := by
      rw [← add_mul, add_assoc, hsum, add_mul, one_mul, two_smul]
    congr 1
    · rw [hYX, hPX]
    · rw [hc, ← neg_mul, ← add_mul]
      simp [Q]
    · rw [Matrix.mul_one, hc, add_neg_cancel]
    · rw [hc, add_comm, hPY]
  have hdH : H.det.natAbs = 2^(Fintype.card ι) := by
    unfold H
    rw [det_fromBlocks_one₁₁, Matrix.one_mul, show (-1 : Matrix ι ι ℤ) - 1 = diagonal (fun _ => -2) by
      ext i j
      by_cases h : i=j
      · subst j
        simp [Matrix.sub_apply, Matrix.neg_apply]
      · simp [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]]
    simp [Matrix.det_diagonal, Int.natAbs_pow]
  have hdR : R.det.natAbs = 2^off.card := by
    unfold R
    rw [det_fromBlocks_one₁₁, hQQ, hQ]
    rw [show (-1 : Matrix ι ι ℤ) - diagonal (fun j => if axis j then 0 else 1) =
      diagonal (fun j => if axis j then -1 else -2) by
      ext i j
      by_cases h : i=j
      · subst j
        cases ha : axis i <;> simp [Matrix.sub_apply, Matrix.neg_apply, ha]
      · simp [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]]
    rw [Matrix.det_diagonal]
    change Int.natAbsHom (∏ j, _) = _
    rw [map_prod]
    have hfun (j : ι) : (if axis j then (-1:ℤ) else -2).natAbs =
        if axis j = false then 2 else 1 := by cases axis j <;> decide
    change (∏ j, (if axis j then (-1:ℤ) else -2).natAbs) = _
    simp_rw [hfun]
    rw [← Finset.prod_filter, Finset.prod_const]
  have hd := congrArg Int.natAbs (congrArg Matrix.det hprod)
  rw [Matrix.det_mul, Matrix.det_mul, Int.natAbs_mul, Int.natAbs_mul, hdR, hdH,
    Matrix.det_fromBlocks_zero₂₁, Int.natAbs_mul, Matrix.det_smul, Matrix.det_smul] at hd
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hd
  have hcard : off.card + on.card = Fintype.card ι := by
    have h := (Finset.univ : Finset ι).card_filter_add_card_filter_not (fun j => axis j = false)
    simpa [off, on, Bool.not_eq_false] using h
  have ht : Int.natAbs (2 : ℤ) = 2 := rfl
  rw [ht] at hd
  have hh : 2^(Fintype.card ι) = (2 : ℕ)^off.card * 2^on.card := by
    rw [← pow_add, hcard]
  have hd' : (2^off.card * 2^(Fintype.card ι)) * M.det.natAbs =
      (2^off.card * 2^(Fintype.card ι)) * (2^on.card * X.det.natAbs * Y.det.natAbs) := by
    calc
      _ = 2^off.card * M.det.natAbs * 2^(Fintype.card ι) := by ring
      _ = (2^(Fintype.card ι) * X.det.natAbs) *
          (2^(Fintype.card ι) * Y.det.natAbs) := hd
      _ = _ := by rw [hh]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hd'

end OddGrid

namespace OddGrid

open Matrix

def transposeGauge {n : ℕ} (k : ℕ) (a : Fin n × Fin n) : ℤ :=
  (-1 : ℤ)^(a.1.val*a.2.val + if k ≤ a.1.val ∧ k ≤ a.2.val then 1 else 0)

theorem transposeGauge_swap {n : ℕ} (k : ℕ) (a : Fin n × Fin n) :
    transposeGauge k a.swap = transposeGauge k a := by
  simp [transposeGauge, Nat.mul_comm, and_comm]

theorem transposeGauge_sq {n : ℕ} (k : ℕ) (a : Fin n × Fin n) :
    transposeGauge k a * transposeGauge k a = 1 := by
  unfold transposeGauge
  rw [← mul_pow]
  simp

theorem central_vertical_gauge (k : ℕ) {n : ℕ} (i j : Fin n) (hi : i.val+1<n)
    (hn : ¬(i.val+1=k ∧ j.val=k)) :
    transposeGauge k (i,j) * transposeGauge k ((⟨i.val+1,hi⟩ : Fin n),j) *
      repairedGrid k k (i,j) ((⟨i.val+1,hi⟩ : Fin n),j) = 1 := by
  let q₀ := if k ≤ i.val ∧ k ≤ j.val then 1 else 0
  let q₁ := if k ≤ i.val+1 ∧ k ≤ j.val then 1 else 0
  let f := if i.val+1=k ∧ k < j.val then 1 else 0
  have hs : repairedGrid k k (i,j) ((⟨i.val+1,hi⟩ : Fin n),j) = (-1 : ℤ)^(j.val+f) := by
    rw [repairedGrid_vertical i j hi, verticalSign_pow, pow_add]
    unfold f
    split_ifs <;> simp
  have he : Even (q₀+q₁+f) := by
    unfold q₀ q₁ f
    split_ifs <;> first | decide | omega
  have ha : (i.val*j.val+q₀) + ((i.val+1)*j.val+q₁) + (j.val+f) =
      2*((i.val+1)*j.val) + (q₀+q₁+f) := by ring
  rw [hs]
  change (-1 : ℤ)^(i.val*j.val+q₀) * (-1 : ℤ)^((i.val+1)*j.val+q₁) *
    (-1 : ℤ)^(j.val+f) = _
  rw [← pow_add, ← pow_add, ha]
  apply (neg_one_pow_eq_one_iff_even (show (-1 : ℤ) ≠ 1 by decide)).mpr
  exact (even_two_mul _).add he

theorem central_transpose_sign (k : ℕ) {n : ℕ} {a b : Fin n × Fin n}
    (h : (squareGrid n).Adj a b)
    (ha : ¬(a.1.val=k ∧ a.2.val=k)) (hb : ¬(b.1.val=k ∧ b.2.val=k)) :
    repairedGrid k k a.swap b.swap = transposeGauge k a * transposeGauge k b * repairedGrid k k a b := by
  have hvert (i j : Fin n) (hi : i.val+1<n) (hn : ¬(i.val+1=k ∧ j.val=k)) :
      repairedGrid k k (i,j).swap ((⟨i.val+1,hi⟩ : Fin n),j).swap =
        transposeGauge k (i,j) * transposeGauge k ((⟨i.val+1,hi⟩ : Fin n),j) *
          repairedGrid k k (i,j) ((⟨i.val+1,hi⟩ : Fin n),j) := by
    rw [show (i,j).swap = (j,i) from rfl,
      show ((⟨i.val+1,hi⟩ : Fin n),j).swap = (j,⟨i.val+1,hi⟩) from rfl,
      repairedGrid_horizontal j i hi, central_vertical_gauge k i j hi hn]
  have hreverse {u v : Fin n × Fin n}
      (h : repairedGrid k k v.swap u.swap =
        transposeGauge k v * transposeGauge k u * repairedGrid k k v u) :
      repairedGrid k k u.swap v.swap =
        transposeGauge k u * transposeGauge k v * repairedGrid k k u v := by
    rw [repairedGrid_symm k k u.swap v.swap, h, mul_comm (transposeGauge k v) (transposeGauge k u),
      repairedGrid_symm k k v u]
  have hswap {u v : Fin n × Fin n}
      (h : repairedGrid k k u.swap v.swap =
        transposeGauge k u * transposeGauge k v * repairedGrid k k u v) :
      repairedGrid k k u v = transposeGauge k u.swap * transposeGauge k v.swap *
        repairedGrid k k u.swap v.swap := by
    rw [transposeGauge_swap, transposeGauge_swap, h]
    calc
      _ = (transposeGauge k u * transposeGauge k u) *
          (transposeGauge k v * transposeGauge k v) * repairedGrid k k u v := by
        rw [transposeGauge_sq, transposeGauge_sq, one_mul, one_mul]
      _ = _ := by ring
  simp only [squareGrid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at h
  rcases a with ⟨i,j⟩
  rcases b with ⟨i',j'⟩
  rcases h with ⟨hs,hEq⟩ | ⟨hs,hEq⟩
  · change j=j' at hEq
    subst j'
    rcases hs with h₁ | h₁
    · have hi : i.val+1<n := h₁ ▸ i'.isLt
      have hI : (⟨i.val+1,hi⟩ : Fin n)=i' := Fin.ext h₁
      have hh : ¬(i.val+1=k ∧ j.val=k) := by simpa only [h₁] using hb
      simpa only [hI] using hvert i j hi hh
    · apply hreverse
      have hi : i'.val+1<n := h₁ ▸ i.isLt
      have hI : (⟨i'.val+1,hi⟩ : Fin n)=i := Fin.ext h₁
      have hh : ¬(i'.val+1=k ∧ j.val=k) := by simpa only [h₁] using ha
      simpa only [hI] using hvert i' j hi hh
  · change i=i' at hEq
    subst i'
    rcases hs with h₁ | h₁
    · have hj : j.val+1<n := h₁ ▸ j'.isLt
      have hJ : (⟨j.val+1,hj⟩ : Fin n)=j' := Fin.ext h₁
      have hh : ¬(j.val+1=k ∧ i.val=k) := by
        simpa only [h₁, and_comm] using hb
      exact hswap (u := (j,i)) (v := (j',i)) (by simpa only [hJ] using hvert j i hj hh)
    · apply hreverse
      have hj : j'.val+1<n := h₁ ▸ j.isLt
      have hJ : (⟨j'.val+1,hj⟩ : Fin n)=j := Fin.ext h₁
      have hh : ¬(j'.val+1=k ∧ i.val=k) := by
        simpa only [h₁, and_comm] using ha
      exact hswap (u := (j',i)) (v := (j,i)) (by simpa only [hJ] using hvert j' i hj hh)

end OddGrid

namespace OddGrid

open Matrix Finset

theorem modTwo_pathChannel (n j : ℕ) :
    modTwoMatrix (pathChannel ℤ n j) = pathChannel (ZMod 2) n j := by
  induction j using Nat.twoStepInduction with
  | zero =>
    change (Int.castRingHom (ZMod 2)).mapMatrix (1 : Matrix (Fin n) (Fin n) ℤ) = 1
    exact map_one _
  | one => exact modTwo_path n
  | more j ih₀ ih₁ =>
    rw [pathChannel, pathChannel]
    change (Int.castRingHom (ZMod 2)).mapMatrix
      (pathMatrix ℤ n * pathChannel ℤ n (j+1) - pathChannel ℤ n j) = _
    rw [map_sub, map_mul]
    change modTwoMatrix (pathMatrix ℤ n) * modTwoMatrix (pathChannel ℤ n (j+1)) -
      modTwoMatrix (pathChannel ℤ n j) = _
    rw [modTwo_path, ih₁, ih₀]

theorem odd_channel_diagonal_F2 (k : ℕ) (j : Fin k) (i : Fin (2*k+1)) :
    (pathMatrix (ZMod 2) (2*k+1) * pathChannel (ZMod 2) (2*k+1) (2*j.val+1)) i i =
      if i.val=j.val ∨ i.val+j.val=2*k then 1 else 0 := by
  have h : modTwoMatrix (pathMatrix ℤ (2*k+1) * pathChannel ℤ (2*k+1) (2*j.val+1)) =
      pathMatrix (ZMod 2) (2*k+1) * pathChannel (ZMod 2) (2*k+1) (2*j.val+1) := by
    change (Int.castRingHom (ZMod 2)).mapMatrix
      (pathMatrix ℤ (2*k+1) * pathChannel ℤ (2*k+1) (2*j.val+1)) = _
    rw [map_mul]
    exact congrArg₂ (· * ·) (modTwo_path _) (modTwo_pathChannel _ _)
  rw [← h]
  exact adjacent_odd_channel_diagonal k j i

/-- Selected diagonal rows detect each odd path channel separately. -/
theorem odd_commuting_zero_of_selected_diagonal (k : ℕ)
    (X : Matrix (Fin (2*k+1)) (Fin (2*k+1)) (ZMod 2))
    (hc : Commute X (pathMatrix (ZMod 2) (2*k+1)))
    (hs : ∀ i j, (i.val+j.val)%2 ≠ 1 → X i j = 0)
    (hd : ∀ j : Fin k, ∃ i : Fin (2*k+1),
      (i.val=j.val ∨ i.val+j.val=2*k) ∧ (pathMatrix (ZMod 2) (2*k+1) * X) i i = 0) :
    X = 0 := by
  classical
  let v := X *ᵥ basisAt (ZMod 2) (2*k+1) 0
  have hX : X = ∑ t : Fin (2*k+1), v t • pathChannel (ZMod 2) (2*k+1) t.val :=
    channels_expand _ X hc
  have hv (t : Fin (2*k+1)) : v t = 0 := by
    by_cases ht : t.val % 2 = 1
    · let j : Fin k := ⟨t.val/2, by have := t.isLt; omega⟩
      have hval : t.val = 2*j.val+1 := by dsimp [j]; omega
      obtain ⟨i, hi, hdiag⟩ := hd j
      have hsum : (pathMatrix (ZMod 2) (2*k+1) * X) i i =
          ∑ s : Fin (2*k+1), v s *
            (pathMatrix (ZMod 2) (2*k+1) * pathChannel (ZMod 2) (2*k+1) s.val) i i := by
        rw [hX, Matrix.mul_sum]
        simp only [Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hsum, Finset.sum_eq_single t] at hdiag
      · simpa only [hval, odd_channel_diagonal_F2, ite_eq_left hi, mul_one] using hdiag
      · intro s _ hne
        by_cases hodd : s.val % 2 = 1
        · let p : Fin k := ⟨s.val/2, by have := s.isLt; omega⟩
          have hp : s.val = 2*p.val+1 := by dsimp [p]; omega
          have hneq : p.val ≠ j.val := by
            intro he
            exact hne (Fin.ext (by omega))
          have hn : ¬(i.val=p.val ∨ i.val+p.val=2*k) := by
            have := p.isLt
            have := j.isLt
            omega
          rw [hp, odd_channel_diagonal_F2, ite_eq_right hn, mul_zero]
        · have hp := parity_coefficients (c := 1) (by omega : 0 < 2*k+1) X hs s hodd
          change v s = 0 at hp
          rw [hp, zero_mul]
      · simp
    · exact parity_coefficients (c := 1) (by omega : 0 < 2*k+1) X hs t ht
  rw [hX]
  simp [hv]

end OddGrid

namespace OddGrid

open Matrix

def axisLow (k : ℕ) (i : Fin k) : Fin (2*k+1) := ⟨i.val, by have := i.isLt; omega⟩

def positiveAxis (k : ℕ) (i : Fin k) : Fin (2*k+1) :=
  if i.val % 2 = 0 then axisLow k i else (axisLow k i).rev

def negativeAxis (k : ℕ) (i : Fin k) : Fin (2*k+1) := (positiveAxis k i).rev

theorem transposeGauge_diagonal_low (k : ℕ) (i : Fin k) :
    transposeGauge k (axisLow k i,axisLow k i) = (-1 : ℤ)^i.val := by
  have hi := i.isLt
  unfold transposeGauge
  have hn : ¬(k ≤ i.val ∧ k ≤ i.val) := by omega
  change (-1 : ℤ)^(i.val*i.val + if k ≤ i.val ∧ k ≤ i.val then 1 else 0) = _
  rw [ite_eq_right hn, add_zero, neg_one_pow_eq_pow_mod_two (i.val*i.val),
    neg_one_pow_eq_pow_mod_two i.val, Nat.mul_mod i.val i.val 2]
  have hh : i.val%2=0 ∨ i.val%2=1 := by omega
  rcases hh with h | h <;> simp [h]

theorem transposeGauge_diagonal_rev_low (k : ℕ) (i : Fin k) :
    transposeGauge k ((axisLow k i).rev,(axisLow k i).rev) = -(-1 : ℤ)^i.val := by
  let j := (axisLow k i).rev
  have hival := i.isLt
  have hEq : j.val = 2*k-i.val := by
    dsimp only [j]
    rw [Fin.val_rev]
    change 2*k+1-(i.val+1)=2*k-i.val
    omega
  have hj : k ≤ j.val := by omega
  have hpar : j.val%2 = i.val%2 := by omega
  change (-1 : ℤ)^(j.val*j.val + if k ≤ j.val ∧ k ≤ j.val then 1 else 0) = _
  rw [ite_eq_left ⟨hj,hj⟩, pow_succ, neg_one_pow_eq_pow_mod_two (j.val*j.val),
    neg_one_pow_eq_pow_mod_two i.val, Nat.mul_mod j.val j.val 2, hpar]
  have hh : i.val%2=0 ∨ i.val%2=1 := by omega
  rcases hh with h | h <;> simp [h]

theorem positiveAxis_gauge (k : ℕ) (i : Fin k) :
    transposeGauge k (positiveAxis k i,positiveAxis k i) = 1 := by
  have hh : i.val%2=0 ∨ i.val%2=1 := by omega
  rcases hh with h | h
  · simp only [positiveAxis, h, ite_true, transposeGauge_diagonal_low]
    rw [neg_one_pow_eq_pow_mod_two, h, pow_zero]
  · simp only [positiveAxis, h, one_ne_zero, ite_false, transposeGauge_diagonal_rev_low]
    rw [neg_one_pow_eq_pow_mod_two, h, pow_one, neg_neg]

theorem negativeAxis_gauge (k : ℕ) (i : Fin k) :
    transposeGauge k (negativeAxis k i,negativeAxis k i) = -1 := by
  have hh : i.val%2=0 ∨ i.val%2=1 := by omega
  rcases hh with h | h
  · simp only [negativeAxis, positiveAxis, h, ite_true, transposeGauge_diagonal_rev_low]
    rw [neg_one_pow_eq_pow_mod_two, h, pow_zero]
  · simp only [negativeAxis, positiveAxis, h, one_ne_zero, ite_false,
      Fin.rev_rev, transposeGauge_diagonal_low]
    rw [neg_one_pow_eq_pow_mod_two, h, pow_one]

theorem positiveAxis_boundary (k : ℕ) (i : Fin k) :
    (positiveAxis k i).val=i.val ∨ (positiveAxis k i).val+i.val=2*k := by
  unfold positiveAxis
  split_ifs
  · exact Or.inl rfl
  · right
    rw [Fin.val_rev]
    have := i.isLt
    change 2*k+1-(i.val+1)+i.val=2*k
    omega

theorem negativeAxis_boundary (k : ℕ) (i : Fin k) :
    (negativeAxis k i).val=i.val ∨ (negativeAxis k i).val+i.val=2*k := by
  unfold negativeAxis positiveAxis
  split_ifs
  · right
    rw [Fin.val_rev]
    have := i.isLt
    change 2*k+1-(i.val+1)+i.val=2*k
    omega
  · rw [Fin.rev_rev]
    exact Or.inl rfl

end OddGrid

namespace OddGrid

open Matrix Finset

abbrev UpperWhite (n : ℕ) := {b : Fin n × Fin n // White b ∧ b.1.val < b.2.val}

def upperOnly {n : ℕ} (x : UpperWhite n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if h : White (i,j) ∧ i.val < j.val then x ⟨(i,j),h⟩ else 0

def symmetricUpper {n : ℕ} (x : UpperWhite n → ZMod 2) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  upperOnly x + (upperOnly x).transpose

theorem upperOnly_eq_zero {n : ℕ} (x : UpperWhite n → ZMod 2) {i j : Fin n}
    (h : ¬(i.val < j.val)) : upperOnly x i j = 0 :=
  dite_eq_right (fun hp => h hp.2)

theorem symmetricUpper_transpose {n : ℕ} (x : UpperWhite n → ZMod 2) :
    (symmetricUpper x).transpose = symmetricUpper x := by
  rw [symmetricUpper, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem symmetricUpper_odd {n : ℕ} (x : UpperWhite n → ZMod 2) {i j : Fin n}
    (h : ¬White (i,j)) : symmetricUpper x i j = 0 := by
  have h' : ¬White (j,i) := fun hw => h (ne_comm.mp hw)
  simp only [symmetricUpper, Matrix.add_apply, Matrix.transpose_apply, upperOnly,
    dite_eq_right (fun (h₁ : White (i,j) ∧ i.val < j.val) => h h₁.1),
    dite_eq_right (fun (h₁ : White (j,i) ∧ j.val < i.val) => h' h₁.1), add_zero]

theorem symmetricUpper_at_upper {n : ℕ} (x : UpperWhite n → ZMod 2)
    (a : UpperWhite n) : symmetricUpper x a.val.1 a.val.2 = x a := by
  have he := a.property
  simp only [symmetricUpper, Matrix.add_apply, Matrix.transpose_apply, upperOnly,
    dite_eq_left he, dite_eq_right (fun (h : White (a.val.2,a.val.1) ∧ a.val.2.val < a.val.1.val) => Nat.lt_asymm he.2 h.2), add_zero]

theorem upper_grid_sum {n : ℕ} (x : UpperWhite n → ZMod 2) (a : Fin n × Fin n) :
    (∑ b : UpperWhite n, gridMatrix (ZMod 2) n a b.val * x b) =
      (pathMatrix (ZMod 2) n * upperOnly x + upperOnly x * pathMatrix (ZMod 2) n) a.1 a.2 := by
  classical
  let f := fun b : Fin n × Fin n => gridMatrix (ZMod 2) n a b * upperOnly x b.1 b.2
  have hp : (∑ b : UpperWhite n, gridMatrix (ZMod 2) n a b.val * x b) = ∑ b : UpperWhite n, f b.val := by
    apply Finset.sum_congr rfl
    intro b _
    simp only [f, upperOnly, dite_eq_left b.property]
  rw [hp, ← grid_apply_channel]
  change (∑ b : UpperWhite n, f b.val) = ∑ b, f b
  calc
    _ = ∑ b ∈ Finset.univ.filter (fun b : Fin n × Fin n => White b ∧ b.1.val < b.2.val), f b := by
      symm
      apply Finset.sum_subtype
      simp
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hn : ¬(White b ∧ b.1.val < b.2.val) := by simpa using hb
      simp only [f, upperOnly, dite_eq_right hn, mul_zero]

theorem gridMatrix_zero_of_nonadj {R : Type*} [Ring R] {n : ℕ} (a b : Fin n × Fin n)
    (h : ¬(squareGrid n).Adj a b) : gridMatrix R n a b = 0 := by
  simp only [squareGrid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, not_or, not_and] at h
  have h₁ (he : a.2 = b.2) : ¬(a.1.val+1=b.1.val ∨ b.1.val+1=a.1.val) := fun h₁ => h.1 h₁ he
  have h₂ (he : a.1 = b.1) : ¬(b.2.val+1=a.2.val ∨ a.2.val+1=b.2.val) := fun h₂ => h.2 h₂.symm he
  unfold gridMatrix
  split_ifs with h₃ h₄ h₄ <;> simp [pathMatrix, h₁, h₂, *]

theorem squareGrid_upper_not_lower {n : ℕ} {a b : Fin n × Fin n}
    (ha : a.1.val < a.2.val) (hb : b.2.val < b.1.val) : ¬(squareGrid n).Adj a b := by
  simp only [squareGrid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]
  rintro (⟨hs,he⟩ | ⟨hs,he⟩)
  · have hh := congrArg Fin.val he
    rcases hs with hs | hs <;> omega
  · have hh := congrArg Fin.val he
    rcases hs with hs | hs <;> omega

theorem upper_combined_sum {n : ℕ} (x : UpperWhite n → ZMod 2) {a : Fin n × Fin n}
    (ha : a.1.val < a.2.val) :
    (pathMatrix (ZMod 2) n * symmetricUpper x + symmetricUpper x * pathMatrix (ZMod 2) n) a.1 a.2 =
      ∑ b : UpperWhite n, gridMatrix (ZMod 2) n a b.val * x b := by
  rw [upper_grid_sum, ← grid_apply_channel, ← grid_apply_channel]
  change (∑ b : Fin n × Fin n, gridMatrix (ZMod 2) n a b * symmetricUpper x b.1 b.2) =
    ∑ b : Fin n × Fin n, gridMatrix (ZMod 2) n a b * upperOnly x b.1 b.2
  apply Finset.sum_congr rfl
  intro b _
  by_cases hu : b.2.val < b.1.val
  · rw [gridMatrix_zero_of_nonadj _ _ (squareGrid_upper_not_lower ha hu), zero_mul, zero_mul]
  · have hz := upperOnly_eq_zero x (i := b.2) (j := b.1) hu
    simp only [symmetricUpper, Matrix.add_apply, Matrix.transpose_apply, hz, add_zero]

theorem diagonal_upper_sum {n : ℕ} (x : UpperWhite n → ZMod 2) (i : Fin n) :
    (∑ b : UpperWhite n, gridMatrix (ZMod 2) n (i,i) b.val * x b) =
      (pathMatrix (ZMod 2) n * symmetricUpper x) i i := by
  rw [upper_grid_sum, symmetricUpper, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply]
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i i)
    (Matrix.transpose_mul (upperOnly x) (pathMatrix (ZMod 2) n))
  rw [path_symmetric] at h
  change (upperOnly x * pathMatrix (ZMod 2) n) i i =
    (pathMatrix (ZMod 2) n * (upperOnly x).transpose) i i at h
  exact congrArg (fun z => (pathMatrix (ZMod 2) n * upperOnly x) i i + z) h

theorem upper_commute_of_off_axis_equations {n : ℕ} (x : UpperWhite n → ZMod 2)
    (hoff : ∀ a : Fin n × Fin n, a.1.val < a.2.val → ¬White a →
      ∑ b : UpperWhite n, gridMatrix (ZMod 2) n a b.val * x b = 0) :
    Commute (symmetricUpper x) (pathMatrix (ZMod 2) n) := by
  let X := symmetricUpper x
  let P := pathMatrix (ZMod 2) n
  let S := P * X + X * P
  have hS : S.transpose = S := by
    simp only [S, Matrix.transpose_add, Matrix.transpose_mul, P, X,
      path_symmetric, symmetricUpper_transpose]
    exact add_comm _ _
  have hoff' {i j : Fin n} (hij : i.val < j.val) : S i j = 0 := by
    have he := upper_combined_sum x (a := (i,j)) hij
    change S i j = _ at he
    rw [he]
    by_cases hw : White (i,j)
    · apply Finset.sum_eq_zero
      intro b _
      have hn : ¬(squareGrid n).Adj (i,j) b.val :=
        fun h => (squareGrid_color h).mp hw b.property.1
      rw [gridMatrix_zero_of_nonadj _ _ hn, zero_mul]
    · exact hoff (i,j) hij hw
  have hzero : S=0 := by
    ext i j
    change S i j = 0
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact hoff' hij
    · have he : i=j := Fin.ext hij
      subst j
      have h := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i i) (Matrix.transpose_mul P X)
      rw [show X.transpose = X from symmetricUpper_transpose x,
        show P.transpose = P from path_symmetric (ZMod 2) n] at h
      change (P * X) i i = (X * P) i i at h
      change (P * X) i i + (X * P) i i = 0
      rw [← h, charTwo_add_self]
    · have he : S i j = S j i := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A j i) hS
      rw [he]
      exact hoff' hij
  change X * P = P * X
  ext i j
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => A i j) hzero
  change (P * X) i j + (X * P) i j = 0 at he
  change (X * P) i j = (P * X) i j
  have hv := congrArg (fun z : ZMod 2 => (P * X) i j + z) he
  simpa only [← add_assoc, charTwo_add_self, zero_add, add_zero] using hv

theorem upper_kernel_zero (k : ℕ) (x : UpperWhite (2*k+1) → ZMod 2)
    (hoff : ∀ a : Fin (2*k+1) × Fin (2*k+1), a.1.val < a.2.val → ¬White a →
      ∑ b : UpperWhite (2*k+1), gridMatrix (ZMod 2) (2*k+1) a b.val * x b = 0)
    (hdiag : ∀ j : Fin k, ∑ b : UpperWhite (2*k+1),
      gridMatrix (ZMod 2) (2*k+1) (positiveAxis k j,positiveAxis k j) b.val * x b = 0) :
    x = 0 := by
  have hX : symmetricUpper x = 0 := by
    apply odd_commuting_zero_of_selected_diagonal k (symmetricUpper x)
      (upper_commute_of_off_axis_equations x hoff)
    · intro i j h
      apply symmetricUpper_odd
      change ¬(i.val % 2 ≠ j.val % 2)
      omega
    · intro j
      exact ⟨positiveAxis k j,positiveAxis_boundary k j,
        (diagonal_upper_sum x (positiveAxis k j)).symm.trans (hdiag j)⟩
  funext b
  have he := symmetricUpper_at_upper x b
  rw [hX, Matrix.zero_apply] at he
  exact he.symm

end OddGrid
