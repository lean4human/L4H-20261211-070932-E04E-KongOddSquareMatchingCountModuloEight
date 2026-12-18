import OddGridCenterChannels

namespace OddGrid

abbrev UpperBlack (n : ℕ) := {b : Fin n × Fin n // ¬White b ∧ b.1.val < b.2.val}

def oddCenter (k : ℕ) : Fin (2*k+1) × Fin (2*k+1) := (gridCenter k,gridCenter k)

def UpperWhite.flip {n : ℕ} (b : UpperWhite n) : WhiteCells n :=
  ⟨b.val.swap, ne_comm.mp b.property.1⟩

def whiteHalfJoin {n : ℕ} : UpperWhite n ⊕ UpperWhite n ≃ WhiteCells n where
  toFun
    | .inl b => ⟨b.val,b.property.1⟩
    | .inr b => b.flip
  invFun b :=
    if hb : b.val.1.val < b.val.2.val then .inl ⟨b.val,b.property,hb⟩
    else .inr ⟨b.val.swap, ne_comm.mp b.property, by
      have hd : b.val.1.val ≠ b.val.2.val := by
        intro h
        exact b.property (congrArg (· % 2) h)
      change b.val.2.val < b.val.1.val
      omega⟩
  left_inv u := by
    cases u with
    | inl b => exact dite_eq_left b.property.2
    | inr b =>
      have h : ¬b.val.2.val < b.val.1.val := b.property.2.not_gt
      have hh : ¬b.flip.val.1.val < b.flip.val.2.val := h
      dsimp only
      rw [dite_eq_right hh]
      rfl
  right_inv b := by
    dsimp only
    split_ifs <;> apply Subtype.ext <;> rfl

theorem axis_pair_ne_center (k : ℕ) {j : Fin k} {d : Fin (2*k+1)}
    (h : d.val=j.val ∨ d.val+j.val=2*k) : d.val ≠ k := by
  have := j.isLt
  omega

theorem axis_pair_unique (k : ℕ) {i j : Fin k} {d : Fin (2*k+1)}
    (hi : d.val=i.val ∨ d.val+i.val=2*k)
    (hj : d.val=j.val ∨ d.val+j.val=2*k) : i=j := by
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  omega

noncomputable def signedAxis (k : ℕ) : Fin k ⊕ Fin k ≃ {d : Fin (2*k+1) // d.val ≠ k} :=
  Equiv.ofBijective (fun x => match x with
    | .inl i => ⟨positiveAxis k i,axis_pair_ne_center k (positiveAxis_boundary k i)⟩
    | .inr i => ⟨negativeAxis k i,axis_pair_ne_center k (negativeAxis_boundary k i)⟩) (by
      constructor
      · intro a b h
        cases a with
        | inl i =>
          cases b with
          | inl j =>
            have he : positiveAxis k i=positiveAxis k j := congrArg Subtype.val h
            have hh := positiveAxis_boundary k j
            rw [← he] at hh
            exact congrArg Sum.inl (axis_pair_unique k (positiveAxis_boundary k i) hh)
          | inr j =>
            have he : positiveAxis k i=negativeAxis k j := congrArg Subtype.val h
            have hh := positiveAxis_gauge k i
            rw [he, negativeAxis_gauge] at hh
            norm_num at hh
        | inr i =>
          cases b with
          | inl j =>
            have he : negativeAxis k i=positiveAxis k j := congrArg Subtype.val h
            have hh := negativeAxis_gauge k i
            rw [he, positiveAxis_gauge] at hh
            norm_num at hh
          | inr j =>
            have he : negativeAxis k i=negativeAxis k j := congrArg Subtype.val h
            have hh := negativeAxis_boundary k j
            rw [← he] at hh
            exact congrArg Sum.inr (axis_pair_unique k (negativeAxis_boundary k i) hh)
      · intro d
        have hs : d.val.val < k ∨ k < d.val.val := by have := d.property; omega
        have hcases (i : Fin k) :
            (positiveAxis k i = axisLow k i ∧ negativeAxis k i = (axisLow k i).rev) ∨
            (negativeAxis k i = axisLow k i ∧ positiveAxis k i = (axisLow k i).rev) := by
          by_cases h : i.val % 2 = 0
          · exact Or.inl (by simp [positiveAxis, negativeAxis, h])
          · exact Or.inr (by simp [positiveAxis, negativeAxis, h])
        rcases hs with hs | hs
        · let i : Fin k := ⟨d.val.val,hs⟩
          have hi : axisLow k i = d.val := Fin.ext rfl
          rcases hcases i with hi' | hi'
          · exact ⟨.inl i, Subtype.ext (hi'.1.trans hi)⟩
          · exact ⟨.inr i, Subtype.ext (hi'.1.trans hi)⟩
        · have hd := d.val.isLt
          let i : Fin k := ⟨2*k-d.val.val,by omega⟩
          have hi : (axisLow k i).rev = d.val := by
            apply Fin.ext
            rw [Fin.val_rev]
            change 2*k+1-((2*k-d.val.val)+1)=d.val.val
            omega
          rcases hcases i with hi' | hi'
          · exact ⟨.inr i, Subtype.ext (hi'.2.trans hi)⟩
          · exact ⟨.inl i, Subtype.ext (hi'.2.trans hi)⟩)

end OddGrid


namespace OddGrid

abbrev CenterBlack (k : ℕ) := BlackPunctured (oddCenter k)
abbrev HalfRow (k : ℕ) := UpperBlack (2*k+1) ⊕ Fin k

def upperBlackEmbed (k : ℕ) (b : UpperBlack (2*k+1)) : CenterBlack k :=
  ⟨b.val,b.property.1,fun he => by
    have hh := b.property.2
    rw [he] at hh
    exact lt_irrefl _ hh⟩

def lowerBlackEmbed (k : ℕ) (b : UpperBlack (2*k+1)) : CenterBlack k :=
  ⟨b.val.swap,fun h => b.property.1 (ne_comm.mp h),fun he => by
    have hh : b.val.swap.2.val < b.val.swap.1.val := b.property.2
    rw [he] at hh
    exact lt_irrefl _ hh⟩

def diagonalBlackEmbed (k : ℕ) (b : {d : Fin (2*k+1) // d.val ≠ k}) : CenterBlack k :=
  ⟨(b.val,b.val),(by simp [White]),fun he => b.property
    (congrArg (fun a => a.1.val) he)⟩

def blackTriangleJoin (k : ℕ) :
    (UpperBlack (2*k+1) ⊕ UpperBlack (2*k+1)) ⊕ {d : Fin (2*k+1) // d.val ≠ k} ≃ CenterBlack k where
  toFun
    | .inl (.inl b) => upperBlackEmbed k b
    | .inl (.inr b) => lowerBlackEmbed k b
    | .inr d => diagonalBlackEmbed k d
  invFun b :=
    if hu : b.val.1.val < b.val.2.val then .inl (.inl ⟨b.val,b.property.1,hu⟩)
    else if hl : b.val.2.val < b.val.1.val then .inl (.inr ⟨b.val.swap,
      fun h => b.property.1 (ne_comm.mp h), hl⟩)
    else .inr ⟨b.val.1, fun hd => b.property.2 (by
      apply Prod.ext <;> apply Fin.ext
      · exact hd
      · change b.val.2.val=k
        omega)⟩
  left_inv u := by
    rcases u with (u | u) | d
    · exact dite_eq_left u.property.2
    · have h : ¬(lowerBlackEmbed k u).val.1.val < (lowerBlackEmbed k u).val.2.val :=
        u.property.2.not_gt
      dsimp only
      rw [dite_eq_right h]
      have hp : (lowerBlackEmbed k u).val.2.val < (lowerBlackEmbed k u).val.1.val := u.property.2
      rw [dite_eq_left hp]
      rfl
    · dsimp only
      erw [dite_eq_right (lt_irrefl d.val.val), dite_eq_right (lt_irrefl d.val.val)]
      rfl
  right_inv b := by
    dsimp only
    split_ifs with hu hl
    · rfl
    · exact Subtype.ext (Prod.swap_swap b.val)
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change b.val.1.val=b.val.2.val
        omega

noncomputable def centerRowJoin (k : ℕ) : HalfRow k ⊕ HalfRow k ≃ CenterBlack k :=
  (Equiv.sumSumSumComm (UpperBlack (2*k+1)) (Fin k) (UpperBlack (2*k+1)) (Fin k)).trans
    ((Equiv.sumCongr (Equiv.refl _) (signedAxis k)).trans (blackTriangleJoin k))

theorem centerRowJoin_upper (k : ℕ) (b : UpperBlack (2*k+1)) :
    centerRowJoin k (.inl (.inl b)) = upperBlackEmbed k b := rfl

theorem centerRowJoin_lower (k : ℕ) (b : UpperBlack (2*k+1)) :
    centerRowJoin k (.inr (.inl b)) = lowerBlackEmbed k b := rfl

end OddGrid

namespace OddGrid

open Matrix Finset

theorem center_not_white (k : ℕ) : ¬White (oddCenter k) := by simp [oddCenter,White]

theorem centered_color_counts (k : ℕ) :
    Fintype.card (CenterBlack k) = Fintype.card (WhiteCells (2*k+1)) := by
  classical
  let n := 2*k+1
  let h := oddCenter k
  have hfull : (∑ b : Fin n × Fin n, checkerSign b) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin n, verticalSign i * (∑ j : Fin n, verticalSign j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.mul_sum Finset.univ (fun j : Fin n => verticalSign j) (verticalSign i)).symm
      _ = _ := by rw [alternating_odd_sum]; simpa only [mul_one] using alternating_odd_sum k
  have hcard : (∑ b : PuncturedCells h, checkerSign b.val) = ∑ b ∈ Finset.univ.erase h, checkerSign b := by
    symm
    apply Finset.sum_subtype
    simp
  have hsum : (∑ b : PuncturedCells h, checkerSign b.val) = 0 := by
    have hpart := Finset.sum_erase_add Finset.univ checkerSign (Finset.mem_univ h)
    rw [← hcard, hfull, checkerSign_black h (center_not_white k)] at hpart
    omega
  rw [← Equiv.sum_comp (colorsEquiv h (center_not_white k)).symm
    (fun b : PuncturedCells h => checkerSign b.val), Fintype.sum_sum_type] at hsum
  change ((∑ b : CenterBlack k, checkerSign b.val) + ∑ b : WhiteCells n, checkerSign b.val) = 0 at hsum
  have hB (b : CenterBlack k) : checkerSign b.val = 1 := checkerSign_black b.val b.property.1
  have hW (b : WhiteCells n) : checkerSign b.val = -1 := checkerSign_white b.val b.property
  simp only [hB,hW,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,mul_neg,mul_one] at hsum
  change (Fintype.card (CenterBlack k) : ℤ) + -(Fintype.card (WhiteCells (2*k+1)) : ℤ) = 0 at hsum
  omega

theorem center_half_card (k : ℕ) :
    Fintype.card (HalfRow k) = Fintype.card (UpperWhite (2*k+1)) := by
  have hB := Fintype.card_congr (centerRowJoin k)
  have hW := Fintype.card_congr (@whiteHalfJoin (2*k+1))
  have h := centered_color_counts k
  rw [Fintype.card_sum] at hB hW
  omega

noncomputable def centerHalfRow (k : ℕ) : UpperWhite (2*k+1) ≃ HalfRow k :=
  Fintype.equivOfCardEq (center_half_card k).symm

def centerAxisRow {k : ℕ} : HalfRow k → Bool
  | .inl _ => false
  | .inr _ => true

noncomputable def centerPlusCoord (k : ℕ) : HalfRow k → Fin (2*k+1) × Fin (2*k+1)
  | .inl b => b.val
  | .inr i => (positiveAxis k i,positiveAxis k i)

noncomputable def centerMinusUpperCoord (k : ℕ) : HalfRow k → Fin (2*k+1) × Fin (2*k+1)
  | .inl b => b.val
  | .inr i => (negativeAxis k i,negativeAxis k i)

noncomputable def halfMatrix (k : ℕ) (coord : HalfRow k → Fin (2*k+1) × Fin (2*k+1)) :
    Matrix (UpperWhite (2*k+1)) (UpperWhite (2*k+1)) ℤ :=
  fun i j => repairedGrid k k (coord (centerHalfRow k i)) j.val

theorem modTwo_repairedGrid {n : ℕ} (k c : ℕ) (a b : Fin n × Fin n) :
    (repairedGrid k c a b : ZMod 2) = gridMatrix (ZMod 2) n a b := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (repaired_grid_modTwo k c a b)
  rw [Int.cast_sub,sub_eq_zero] at h
  convert h using 1
  unfold gridMatrix pathMatrix
  split_ifs <;> norm_num

theorem centered_half_nonsing (k : ℕ) (x : UpperWhite (2*k+1) → ZMod 2)
    (h : modTwoMatrix (halfMatrix k (centerPlusCoord k)) *ᵥ x = 0) :
    x = 0 := by
  have he (i : HalfRow k) : (∑ b : UpperWhite (2*k+1),
      gridMatrix (ZMod 2) (2*k+1) (centerPlusCoord k i) b.val * x b) = 0 := by
    have H := congrFun h ((centerHalfRow k).symm i)
    change (∑ b : UpperWhite (2*k+1), (repairedGrid k k
      (centerPlusCoord k (centerHalfRow k ((centerHalfRow k).symm i))) b.val : ZMod 2) * x b) = 0 at H
    simp only [Equiv.apply_symm_apply, modTwo_repairedGrid] at H
    exact H
  apply upper_kernel_zero k x
  · intro a ha hb
    exact he (.inl ⟨a,hb,ha⟩)
  · exact fun j => he (.inr j)

end OddGrid


namespace OddGrid

open Matrix

theorem centered_half_det_odd (k : ℕ) :
    (halfMatrix k (centerPlusCoord k)).det.natAbs % 2 = 1 := by
  classical
  let A := halfMatrix k (centerPlusCoord k)
  have h : (modTwoMatrix A).det ≠ 0 := by
    intro hzero
    obtain ⟨x,hx,hx'⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := modTwoMatrix A)).mpr hzero
    exact hx (centered_half_nonsing k x hx')
  have he : (A.det : ZMod 2) ≠ 0 := by
    rw [show (A.det : ZMod 2) = (modTwoMatrix A).det from (Int.castRingHom (ZMod 2)).map_det A]
    exact h
  have hh (q : ℤ) : q.natAbs % 2 = 0 → ((q : ZMod 2) = 0) := by
    intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    apply Int.natAbs_dvd_natAbs.mp
    exact Nat.dvd_of_mod_eq_zero h
  change A.det.natAbs % 2 = 1
  by_contra hnot
  exact he (hh A.det (by omega))

end OddGrid

namespace OddGrid

open Matrix Finset

abbrev HW (k : ℕ) := UpperWhite (2*k+1)

noncomputable def centerRowEquiv (k : ℕ) : HW k ⊕ HW k ≃ CenterBlack k :=
  (Equiv.sumCongr (centerHalfRow k) (centerHalfRow k)).trans (centerRowJoin k)

noncomputable def centerColumnEquiv (k : ℕ) : HW k ⊕ HW k ≃ WhiteCells (2*k+1) :=
  whiteHalfJoin

theorem center_row_upper (k : ℕ) (i : HW k) :
    (centerRowEquiv k (.inl i)).val = centerPlusCoord k (centerHalfRow k i) := by
  change (centerRowJoin k (.inl (centerHalfRow k i))).val = _
  cases centerHalfRow k i <;> rfl

theorem center_row_lower (k : ℕ) (i : HW k) :
    (centerRowEquiv k (.inr i)).val = (centerMinusUpperCoord k (centerHalfRow k i)).swap := by
  change (centerRowJoin k (.inr (centerHalfRow k i))).val = _
  cases centerHalfRow k i <;> rfl

theorem center_axis_filter_card (k : ℕ) :
    (Finset.univ.filter (fun i : HW k => centerAxisRow (centerHalfRow k i) = true)).card = k := by
  classical
  let p : Fin k ↪ HW k :=
    ⟨fun j => (centerHalfRow k).symm (.inr j),fun a b h => Sum.inr.inj ((centerHalfRow k).symm.injective h)⟩
  have he : Finset.univ.map p =
      Finset.univ.filter (fun i : HW k => centerAxisRow (centerHalfRow k i) = true) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_map]
    cases h : centerHalfRow k i with
    | inl b =>
      constructor
      · rintro ⟨j,hj⟩
        have hh := congrArg (centerHalfRow k) hj
        change (centerHalfRow k) ((centerHalfRow k).symm (.inr j)) = _ at hh
        rw [Equiv.apply_symm_apply,h] at hh
        contradiction
      · intro he
        simp [centerAxisRow] at he
    | inr j =>
      simp only [centerAxisRow]
      exact iff_of_true ⟨j,(centerHalfRow k).symm_apply_eq.mpr h.symm⟩ trivial
  rw [← he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem transposeGauge_unit {n : ℕ} (k : ℕ) (a : Fin n × Fin n) :
    (transposeGauge k a).natAbs = 1 := by simp [transposeGauge,Int.natAbs_pow]

theorem central_transpose_sign_all (k : ℕ) {a b : Fin (2*k+1) × Fin (2*k+1)}
    (ha : a ≠ oddCenter k) (hb : b ≠ oddCenter k) :
    repairedGrid k k a.swap b.swap = transposeGauge k a * transposeGauge k b * repairedGrid k k a b := by
  by_cases h : (squareGrid (2*k+1)).Adj a b
  · apply central_transpose_sign k h
    · rintro ⟨h1,h2⟩
      exact ha (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · rintro ⟨h1,h2⟩
      exact hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
  · have hn : ¬(squareGrid (2*k+1)).Adj a.swap b.swap :=
      fun he => h ((squareGridSwap (2*k+1)).map_rel_iff.mp he)
    rw [repairedGrid_zero _ _ h,repairedGrid_zero _ _ hn,mul_zero]

noncomputable def centerDiagonal (k : ℕ) : HW k → Bool := fun i => centerAxisRow (centerHalfRow k i)

noncomputable def centerFullMatrix (k : ℕ) :
    Matrix (HW k ⊕ HW k) (HW k ⊕ HW k) ℤ :=
  fun i j => repairedGrid k k (centerRowEquiv k i).val (centerColumnEquiv k j).val

noncomputable def centerRowGauge (k : ℕ) : HW k ⊕ HW k → ℤ
  | .inl _ => 1
  | .inr i => transposeGauge k (centerMinusUpperCoord k (centerHalfRow k i))

noncomputable def centerColGauge (k : ℕ) : HW k ⊕ HW k → ℤ
  | .inl _ => 1
  | .inr j => transposeGauge k j.val

theorem center_row_plus_ne (k : ℕ) (i : HW k) :
    centerPlusCoord k (centerHalfRow k i) ≠ oddCenter k := by
  rw [← center_row_upper]
  exact (centerRowEquiv k (.inl i)).property.2

theorem center_row_minus_ne (k : ℕ) (i : HW k) :
    centerMinusUpperCoord k (centerHalfRow k i) ≠ oddCenter k := by
  intro h
  apply (centerRowEquiv k (.inr i)).property.2
  rw [center_row_lower,h]
  rfl

theorem white_ne_center (k : ℕ) (j : HW k) : j.val ≠ oddCenter k :=
  fun h => center_not_white k (h ▸ j.property.1)

theorem center_matrix_block (k : ℕ) :
    let X := halfMatrix k (centerPlusCoord k)
    let Y := halfMatrix k (centerMinusUpperCoord k)
    let P := axisDiagonal (centerDiagonal k)
    diagonal (centerRowGauge k) * centerFullMatrix k * diagonal (centerColGauge k) =
      fromBlocks X (P*X) (-P*Y) Y := by
  dsimp only
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j
  · simp [centerFullMatrix, center_row_upper, centerColumnEquiv, whiteHalfJoin,
      centerRowGauge,centerColGauge,halfMatrix]
  · simp only [centerFullMatrix, center_row_upper, centerColumnEquiv, whiteHalfJoin,
      centerRowGauge,centerColGauge, Matrix.fromBlocks_apply₁₂, axisDiagonal, Matrix.diagonal_mul,
      one_mul, halfMatrix]
    cases he : centerHalfRow k i with
    | inl b =>
      have hn : ¬(squareGrid (2*k+1)).Adj b.val j.val.swap :=
        squareGrid_upper_not_lower b.property.2 j.property.2
      change repairedGrid k k b.val j.val.swap * transposeGauge k j.val =
        (if centerDiagonal k i then 1 else 0) * repairedGrid k k b.val j.val
      rw [repairedGrid_zero _ _ hn]
      simp [centerDiagonal,he,centerAxisRow]
    | inr d =>
      let a := (positiveAxis k d,positiveAxis k d)
      have ha : a ≠ oddCenter k := by
        have h := axis_pair_ne_center k (positiveAxis_boundary k d)
        exact fun he => h (congrArg (fun x => x.1.val) he)
      have hs := central_transpose_sign_all k ha (white_ne_center k j)
      change repairedGrid k k a j.val.swap * transposeGauge k j.val =
        (if centerDiagonal k i then 1 else 0) * repairedGrid k k a j.val
      change repairedGrid k k a j.val.swap =
        transposeGauge k a * transposeGauge k j.val * repairedGrid k k a j.val at hs
      rw [hs]
      simp [a,positiveAxis_gauge,centerDiagonal,he,centerAxisRow]
      rw [mul_comm (transposeGauge k j.val),mul_assoc,transposeGauge_sq,mul_one]
  · simp only [centerFullMatrix, center_row_lower, centerColumnEquiv, whiteHalfJoin,
      centerRowGauge,centerColGauge, Matrix.fromBlocks_apply₂₁, Matrix.neg_mul, Matrix.neg_apply,
      axisDiagonal, Matrix.diagonal_mul,mul_one,halfMatrix]
    cases he : centerHalfRow k i with
    | inl b =>
      have hn : ¬(squareGrid (2*k+1)).Adj b.val.swap j.val :=
        fun h => squareGrid_upper_not_lower j.property.2 b.property.2 h.symm
      change transposeGauge k b.val * repairedGrid k k b.val.swap j.val =
        -((if centerDiagonal k i then 1 else 0)*repairedGrid k k b.val j.val)
      rw [repairedGrid_zero _ _ hn]
      simp [centerDiagonal,he,centerAxisRow]
    | inr d =>
      let a := (negativeAxis k d,negativeAxis k d)
      change transposeGauge k a * repairedGrid k k a j.val =
        -((if centerDiagonal k i then 1 else 0)*repairedGrid k k a j.val)
      simp [a,negativeAxis_gauge,centerDiagonal,he,centerAxisRow]
  · simp only [centerFullMatrix, center_row_lower, centerColumnEquiv, whiteHalfJoin,
      centerRowGauge,centerColGauge, Matrix.fromBlocks_apply₂₂,halfMatrix]
    let a := centerMinusUpperCoord k (centerHalfRow k i)
    have hs := central_transpose_sign_all k (center_row_minus_ne k i) (white_ne_center k j)
    change transposeGauge k a * repairedGrid k k a.swap j.val.swap * transposeGauge k j.val =
      repairedGrid k k a j.val
    rw [hs]
    calc
      _ = (transposeGauge k a * transposeGauge k a) *
          (transposeGauge k j.val * transposeGauge k j.val) * repairedGrid k k a j.val := by ring
      _ = _ := by rw [transposeGauge_sq,transposeGauge_sq,one_mul,one_mul]

end OddGrid

namespace OddGrid

open Matrix Finset

theorem abs_centerFullMatrix (k : ℕ) :
    (centerFullMatrix k).det.natAbs = gridMatchingCount (oddCenter k) := by
  classical
  let r := @puncturedRelation (2*k+1) (oddCenter k)
  let e := (centerColumnEquiv k).symm.trans (centerRowEquiv k)
  let A := anyRepairedMatrix e
  have hcard : gridMatchingCount (oddCenter k) =
      Nat.card {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
    Nat.card_congr (perfectMatchingIso (puncturedGridIso (oddCenter k) (center_not_white k)))
  obtain ⟨s,hs,hp⟩ := any_uniform_sign (center_not_white k) e
  have hz (a b : WhiteCells (2*k+1)) (hn : ¬r (e a) b) : A a b = 0 :=
    repairedGrid_zero _ _ hn
  have he : centerFullMatrix k = A.submatrix (centerColumnEquiv k) (centerColumnEquiv k) := by
    ext i j
    change repairedGrid k k (centerRowEquiv k i).val (centerColumnEquiv k j).val =
      repairedGrid k k (e (centerColumnEquiv k i)).val (centerColumnEquiv k j).val
    simp [e]
  rw [he, Matrix.det_submatrix_equiv_self, hcard]
  exact natAbs_det_eq_matching_count r e A s hs hz hp

theorem abs_diagonal_units {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ)
    (hf : ∀ i, (f i).natAbs = 1) : (diagonal f).det.natAbs = 1 := by
  rw [Matrix.det_diagonal]
  change Int.natAbsHom (∏ i, f i) = 1
  rw [map_prod]
  change (∏ i, (f i).natAbs) = 1
  simp [hf]

theorem centered_grid_product (k : ℕ) :
    gridMatchingCount (oddCenter k) = 2^k * (halfMatrix k (centerPlusCoord k)).det.natAbs *
      (halfMatrix k (centerMinusUpperCoord k)).det.natAbs := by
  classical
  let X := halfMatrix k (centerPlusCoord k)
  let Y := halfMatrix k (centerMinusUpperCoord k)
  let a := centerDiagonal k
  have he : (1-axisDiagonal a)*X = (1-axisDiagonal a)*Y := by
    rw [sub_mul,sub_mul,one_mul,one_mul]
    ext i j
    simp only [Matrix.sub_apply,axisDiagonal,Matrix.diagonal_mul]
    cases hi : centerHalfRow k i <;>
      simp [a,centerDiagonal,centerAxisRow,hi,X,Y,halfMatrix,centerPlusCoord,centerMinusUpperCoord]
  have hr (i : HW k ⊕ HW k) : (centerRowGauge k i).natAbs = 1 := by
    cases i
    · rfl
    · exact transposeGauge_unit _ _
  have hc (i : HW k ⊕ HW k) : (centerColGauge k i).natAbs = 1 := by
    cases i
    · rfl
    · exact transposeGauge_unit _ _
  have hf := reflection_block_det a X Y he
  dsimp only at hf
  have hg := congrArg Int.natAbs (congrArg Matrix.det (center_matrix_block k))
  rw [Matrix.det_mul,Matrix.det_mul,Int.natAbs_mul,Int.natAbs_mul,
    abs_diagonal_units _ hr,abs_diagonal_units _ hc,one_mul,mul_one,abs_centerFullMatrix] at hg
  rw [hg]
  change _ = 2^k * X.det.natAbs * Y.det.natAbs
  have hcard : (Finset.univ.filter fun j => a j = true).card = k := center_axis_filter_card k
  rw [hf,hcard]

end OddGrid

namespace OddGrid

open Matrix

def antiSwap {n : ℕ} (a : Fin n × Fin n) : Fin n × Fin n := (a.2.rev,a.1.rev)

theorem antiSwap_involutive {n : ℕ} : Function.Involutive (@antiSwap n) := by
  intro a
  cases a
  simp [antiSwap]

theorem antiSwap_adj {n : ℕ} (a b : Fin n × Fin n) :
    (squareGrid n).Adj (antiSwap a) (antiSwap b) ↔ (squareGrid n).Adj a b := by
  simp [squareGrid,antiSwap,pathGraph_reverse,or_comm]

def antiGauge {n : ℕ} (k : ℕ) (a : Fin n × Fin n) : ℤ :=
  (-1 : ℤ)^(a.1.val*a.2.val + if a.1.val < k ∧ k < a.2.val then 1 else 0)

theorem antiGauge_abs {n : ℕ} (k : ℕ) (a : Fin n × Fin n) :
    (antiGauge k a).natAbs = 1 := by simp [antiGauge,Int.natAbs_pow]

theorem anti_vertical (k : ℕ) (i j : Fin (2*k+1)) (hi : i.val+1 < 2*k+1) :
    let a := (i,j)
    let b := ((⟨i.val+1,hi⟩ : Fin (2*k+1)),j)
    repairedGrid k k (antiSwap a) (antiSwap b) =
      antiGauge k a * antiGauge k b * repairedGrid k k a b := by
  dsimp only
  let u : Fin (2*k+1) := (⟨i.val+1,hi⟩ : Fin (2*k+1)).rev
  have hu : u.val+1 < 2*k+1 := by
    change (⟨i.val+1,hi⟩ : Fin (2*k+1)).rev.val+1 < 2*k+1
    rw [Fin.val_rev]
    change 2*k+1-(i.val+1+1)+1 < 2*k+1
    omega
  have he : (⟨u.val+1,hu⟩ : Fin (2*k+1)) = i.rev := by
    apply Fin.ext
    change (⟨i.val+1,hi⟩ : Fin (2*k+1)).rev.val+1 = i.rev.val
    rw [Fin.val_rev, Fin.val_rev]
    change 2*k+1-(i.val+1+1)+1=2*k+1-(i.val+1)
    omega
  have hhor : repairedGrid k k (antiSwap (i,j)) (antiSwap ((⟨i.val+1,hi⟩ : Fin (2*k+1)),j)) = 1 := by
    change repairedGrid k k (j.rev,i.rev) (j.rev,u) = 1
    rw [repairedGrid_symm k k (j.rev,i.rev) (j.rev,u), ← he, repairedGrid_horizontal]
  let q₀ : ℕ := if i.val < k ∧ k < j.val then 1 else 0
  let q₁ : ℕ := if i.val+1 < k ∧ k < j.val then 1 else 0
  let f : ℕ := if i.val+1=k ∧ k < j.val then 1 else 0
  have hw : repairedGrid k k (i,j) ((⟨i.val+1,hi⟩ : Fin (2*k+1)),j) = (-1 : ℤ)^(j.val+f) := by
    rw [repairedGrid_vertical i j hi, verticalSign_pow, pow_add]
    unfold f
    split_ifs <;> simp
  have hb : Even (q₀+q₁+f) := by
    unfold q₀ q₁ f
    split_ifs <;> first | decide | omega
  rw [hhor, hw]
  change (1 : ℤ) = (-1 : ℤ)^(i.val*j.val+q₀) *
    (-1 : ℤ)^((i.val+1)*j.val+q₁) * (-1 : ℤ)^(j.val+f)
  rw [← pow_add, ← pow_add, show (i.val*j.val+q₀)+((i.val+1)*j.val+q₁)+(j.val+f) =
    2*((i.val+1)*j.val)+(q₀+q₁+f) by ring]
  symm
  exact (neg_one_pow_eq_one_iff_even (show (-1 : ℤ) ≠ 1 by decide)).mpr ((even_two_mul _).add hb)

theorem anti_horizontal (k : ℕ) (i j : Fin (2*k+1)) (hj : j.val+1 < 2*k+1) :
    let a := (i,j)
    let b := (i,(⟨j.val+1,hj⟩ : Fin (2*k+1)))
    repairedGrid k k (antiSwap a) (antiSwap b) =
      antiGauge k a * antiGauge k b * repairedGrid k k a b := by
  dsimp only
  let u : Fin (2*k+1) := (⟨j.val+1,hj⟩ : Fin (2*k+1)).rev
  have hu : u.val+1 < 2*k+1 := by
    change (⟨j.val+1,hj⟩ : Fin (2*k+1)).rev.val+1 < 2*k+1
    rw [Fin.val_rev]
    change 2*k+1-(j.val+1+1)+1 < 2*k+1
    omega
  have he : (⟨u.val+1,hu⟩ : Fin (2*k+1)) = j.rev := by
    apply Fin.ext
    change (⟨j.val+1,hj⟩ : Fin (2*k+1)).rev.val+1 = j.rev.val
    rw [Fin.val_rev, Fin.val_rev]
    change 2*k+1-(j.val+1+1)+1=2*k+1-(j.val+1)
    omega
  let q₀ : ℕ := if i.val < k ∧ k < j.val then 1 else 0
  let q₁ : ℕ := if i.val < k ∧ k < j.val+1 then 1 else 0
  let f : ℕ := if j.val=k ∧ i.val < k then 1 else 0
  have hb : (q₀+q₁) % 2 = f % 2 := by
    unfold q₀ q₁ f
    split_ifs <;> first | decide | omega
  have hr : u.val+1=k ∧ k < i.rev.val ↔ j.val=k ∧ i.val < k := by
    have hjj : u.val+1=j.rev.val := congrArg Fin.val he
    have hii := i.isLt
    have hju := j.isLt
    rw [hjj, Fin.val_rev, Fin.val_rev]
    omega
  have hw : repairedGrid k k (antiSwap (i,j)) (antiSwap (i, (⟨j.val+1,hj⟩ : Fin (2*k+1)))) =
      (-1 : ℤ)^(i.val+f) := by
    change repairedGrid k k (j.rev,i.rev) (u,i.rev) = _
    rw [repairedGrid_symm k k (j.rev,i.rev) (u,i.rev), ← he, repairedGrid_vertical u i.rev hu,
      reflected_sign, verticalSign_pow,pow_add]
    unfold f
    simp only [hr]
    split_ifs <;> simp
  rw [hw,repairedGrid_horizontal i j hj,mul_one]
  change (-1 : ℤ)^(i.val+f) = (-1 : ℤ)^(i.val*j.val+q₀) * (-1 : ℤ)^(i.val*(j.val+1)+q₁)
  rw [← pow_add, show (i.val*j.val+q₀)+(i.val*(j.val+1)+q₁) =
    2*(i.val*j.val)+i.val+(q₀+q₁) by ring,neg_one_pow_eq_pow_mod_two (i.val+f),
    neg_one_pow_eq_pow_mod_two (2*(i.val*j.val)+i.val+(q₀+q₁))]
  congr 1
  omega

theorem center_anti_sign (k : ℕ) (a b : Fin (2*k+1) × Fin (2*k+1)) :
    repairedGrid k k (antiSwap a) (antiSwap b) =
      antiGauge k a * antiGauge k b * repairedGrid k k a b := by
  by_cases h : (squareGrid (2*k+1)).Adj a b
  · have hreverse {u v : Fin (2*k+1) × Fin (2*k+1)}
        (h : repairedGrid k k (antiSwap v) (antiSwap u) =
          antiGauge k v * antiGauge k u * repairedGrid k k v u) :
        repairedGrid k k (antiSwap u) (antiSwap v) =
          antiGauge k u * antiGauge k v * repairedGrid k k u v := by
      rw [repairedGrid_symm k k (antiSwap u) (antiSwap v), h,
        mul_comm (antiGauge k v) (antiGauge k u), repairedGrid_symm k k v u]
    simp only [squareGrid,SimpleGraph.boxProd_adj,SimpleGraph.pathGraph_adj] at h
    rcases a with ⟨i,j⟩
    rcases b with ⟨i',j'⟩
    rcases h with ⟨hs,hEq⟩ | ⟨hs,hEq⟩
    · change j=j' at hEq
      subst j'
      rcases hs with h₁ | h₁
      · have hi : i.val+1<2*k+1 := h₁ ▸ i'.isLt
        have hI : (⟨i.val+1,hi⟩ : Fin (2*k+1))=i' := Fin.ext h₁
        simpa only [hI] using anti_vertical k i j hi
      · apply hreverse
        have hi : i'.val+1<2*k+1 := h₁ ▸ i.isLt
        have hI : (⟨i'.val+1,hi⟩ : Fin (2*k+1))=i := Fin.ext h₁
        simpa only [hI] using anti_vertical k i' j hi
    · change i=i' at hEq
      subst i'
      rcases hs with h₁ | h₁
      · have hj : j.val+1<2*k+1 := h₁ ▸ j'.isLt
        have hJ : (⟨j.val+1,hj⟩ : Fin (2*k+1))=j' := Fin.ext h₁
        simpa only [hJ] using anti_horizontal k i j hj
      · apply hreverse
        have hj : j'.val+1<2*k+1 := h₁ ▸ j.isLt
        have hJ : (⟨j'.val+1,hj⟩ : Fin (2*k+1))=j := Fin.ext h₁
        simpa only [hJ] using anti_horizontal k i j' hj
  · have hn : ¬(squareGrid (2*k+1)).Adj (antiSwap a) (antiSwap b) :=
      fun he => h ((antiSwap_adj a b).mp he)
    rw [repairedGrid_zero _ _ h,repairedGrid_zero _ _ hn,mul_zero]

end OddGrid

namespace OddGrid

open Matrix

theorem antiSwap_upper (k : ℕ) (a : Fin (2*k+1) × Fin (2*k+1)) (h : a.1.val < a.2.val) :
    (antiSwap a).1.val < (antiSwap a).2.val := by
  change a.2.rev.val < a.1.rev.val
  rw [Fin.val_rev,Fin.val_rev]
  have := a.1.isLt
  have := a.2.isLt
  omega

theorem antiSwap_white (k : ℕ) (a : Fin (2*k+1) × Fin (2*k+1)) :
    White (antiSwap a) ↔ White a := by
  have hp (i : Fin (2*k+1)) : i.rev.val % 2 = i.val % 2 := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  change a.2.rev.val % 2 ≠ a.1.rev.val % 2 ↔ _
  rw [hp,hp]
  exact ne_comm

def antiWhite (k : ℕ) : Equiv.Perm (HW k) :=
  let f := fun a : HW k => (⟨antiSwap a.val,(antiSwap_white k a.val).mpr a.property.1,
    antiSwap_upper k a.val a.property.2⟩ : HW k)
  Function.Involutive.toPerm f (fun a => Subtype.ext (antiSwap_involutive a.val))

def antiBlackUpper (k : ℕ) : Equiv.Perm (UpperBlack (2*k+1)) :=
  let f := fun a : UpperBlack (2*k+1) => (⟨antiSwap a.val,
    fun h => a.property.1 ((antiSwap_white k a.val).mp h),
    antiSwap_upper k a.val a.property.2⟩ : UpperBlack (2*k+1))
  Function.Involutive.toPerm f (fun a => Subtype.ext (antiSwap_involutive a.val))

def antiHalfRow (k : ℕ) : Equiv.Perm (HalfRow k) := Equiv.sumCongr (antiBlackUpper k) 1

theorem antiHalfRow_coord (k : ℕ) (a : HalfRow k) :
    centerMinusUpperCoord k (antiHalfRow k a) = antiSwap (centerPlusCoord k a) := by
  cases a <;> rfl

theorem centered_half_det_equal (k : ℕ) :
    (halfMatrix k (centerMinusUpperCoord k)).det.natAbs =
      (halfMatrix k (centerPlusCoord k)).det.natAbs := by
  classical
  let X := halfMatrix k (centerPlusCoord k)
  let Y := halfMatrix k (centerMinusUpperCoord k)
  let eR := (centerHalfRow k).symm.permCongr (antiHalfRow k)
  let eC := antiWhite k
  let l := fun i : HW k => antiGauge k (centerPlusCoord k (centerHalfRow k i))
  let r := fun j : HW k => antiGauge k j.val
  have he : Y.submatrix eR eC = diagonal l * X * diagonal r := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change repairedGrid k k (centerMinusUpperCoord k (centerHalfRow k (eR i))) (antiSwap j.val) =
      l i * repairedGrid k k (centerPlusCoord k (centerHalfRow k i)) j.val * r j
    have hr : centerHalfRow k (eR i) = antiHalfRow k (centerHalfRow k i) := by
      simp [eR,Equiv.permCongr_apply]
    rw [hr,antiHalfRow_coord,center_anti_sign]
    dsimp only [l,r]
    ring
  have h₀ := Matrix.abs_det_submatrix_equiv_equiv eR eC Y
  have ha : (Y.submatrix eR eC).det.natAbs = Y.det.natAbs := by
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at h₀
    exact Int.ofNat_inj.mp h₀
  rw [he,Matrix.det_mul,Matrix.det_mul,Int.natAbs_mul,Int.natAbs_mul,
    abs_diagonal_units l (fun _ => antiGauge_abs _ _),
    abs_diagonal_units r (fun _ => antiGauge_abs _ _),one_mul,mul_one] at ha
  exact ha.symm

theorem center_count_odd_square (k : ℕ) :
    ∃ c : ℕ, c % 2 = 1 ∧ gridMatchingCount (gridCenter k,gridCenter k) = 2^k*c^2 := by
  let c := (halfMatrix k (centerPlusCoord k)).det.natAbs
  refine ⟨c,centered_half_det_odd k,?_⟩
  change gridMatchingCount (oddCenter k) = 2^k*c^2
  rw [centered_grid_product, centered_half_det_equal, pow_two]
  ring

end OddGrid

namespace OddGrid

theorem grid_count_eq_frozen (k : ℕ) :
    let Cell := Fin (2*k+1) × Fin (2*k+1)
    let P (h : Cell) : SimpleGraph {b : Cell // b ≠ h} :=
      { Adj := fun a b =>
          (a.val.1.val = b.val.1.val ∧
            (a.val.2.val + 1 = b.val.2.val ∨ b.val.2.val + 1 = a.val.2.val)) ∨
          (a.val.2.val = b.val.2.val ∧
            (a.val.1.val + 1 = b.val.1.val ∨ b.val.1.val + 1 = a.val.1.val))
        symm.symm := by intro a b h; rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
                        <;> first | exact Or.inl ⟨h₁.symm,h₂.symm⟩ | exact Or.inr ⟨h₁.symm,h₂.symm⟩
        loopless.irrefl := by intro a; simp }
    Nat.card (Σ h : Cell, {M : (P h).Subgraph // M.IsPerfectMatching}) =
      ∑ h : Cell, gridMatchingCount h := by
  classical
  intro Cell P
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro h _
  have he : P h = puncturedGrid h := by
    ext a b
    simp only [P, puncturedGrid, squareGrid, SimpleGraph.induce_adj, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]
    tauto
  rw [he]
  rfl

end OddGrid
