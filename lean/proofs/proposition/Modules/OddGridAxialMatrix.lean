import OddGridChannels

namespace OddGrid

open Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

theorem det_updateCol_mulVec (B : Matrix ι ι ℤ) (j : ι) (c : ι → ℤ) :
    (B.updateCol j (B *ᵥ c)).det = c j * B.det := by
  have hv : B *ᵥ c = fun k => ∑ i, (c i) • B k i := by
    funext k
    change (∑ i, B k i * c i) = ∑ i, (c i) • B k i
    simp only [smul_eq_mul, Int.mul_comm]
  rw [hv, Matrix.det_updateCol_sum, smul_eq_mul]

theorem odd_det_updateCol_of_odd_coefficient (B : Matrix ι ι ℤ) (hb : Odd B.det)
    (j : ι) (c r : ι → ℤ) (hc : Odd (c j)) :
    Odd ((B.updateCol j (B *ᵥ c - (2 : ℤ) • r)).det) := by
  rw [sub_eq_add_neg, Matrix.det_updateCol_add, det_updateCol_mulVec,
    ← neg_smul, Matrix.det_updateCol_smul]
  have hh : Even (-(2 : ℤ) * (B.updateCol j r).det) := ⟨-(B.updateCol j r).det, by ring⟩
  exact (hc.mul hb).add_even hh

theorem pow_two_succ_dvd_det_of_lifted_column (A B : Matrix ι ι ℤ) (hb : Odd B.det)
    (p : α ↪ ι) (a₀ : α) (c r : ι → ℤ) (hc : Odd (c (p a₀)))
    (he : ∀ a i, (2 : ℤ) ∣ (A * B) i (p a))
    (hl : ∀ i, (4 : ℤ) ∣ (A *ᵥ (B *ᵥ c - (2 : ℤ) • r)) i) :
    (2 : ℤ)^(Fintype.card α + 1) ∣ A.det := by
  classical
  let B' := B.updateCol (p a₀) (B *ᵥ c - (2 : ℤ) • r)
  let e : α → ℕ := fun a => 1 + if a = a₀ then 1 else 0
  have hs : ∑ a, e a = Fintype.card α + 1 := by simp [e, Finset.sum_add_distrib]
  rw [← hs]
  apply pow_two_dvd_det_of_selected_columns A B'
    (odd_det_updateCol_of_odd_coefficient B hb (p a₀) c r hc) p e
  intro a i
  rw [show A * B' = (A * B).updateCol (p a₀)
    (A *ᵥ (B *ᵥ c - (2 : ℤ) • r)) from Matrix.mul_updateCol _ _ _ _]
  by_cases ha : a = a₀
  · subst a
    simpa [e] using hl i
  · simpa [e, ha, Matrix.updateCol_apply, (p.injective.ne ha)] using he a i

end OddGrid

namespace OddGrid

open Matrix Finset

def bandMatrix {R : Type*} [Zero R] (n : ℕ)
    (up down : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i.val + 1 = j.val then up i.val
    else if j.val + 1 = i.val then down j.val else 0

theorem path_eq_band (R : Type*) [Ring R] (n : ℕ) :
    pathMatrix R n = bandMatrix n (fun _ => (1 : R)) (fun _ => 1) := by
  ext i j
  simp only [pathMatrix, bandMatrix]
  split_ifs <;> simp_all

theorem path_symmetric (R : Type*) [Ring R] (n : ℕ) :
    (pathMatrix R n).transpose = pathMatrix R n := by
  ext i j
  exact if_congr (or_comm ..) rfl rfl

theorem path_mul_entry {R : Type*} [Ring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (pathMatrix R n * X) i j =
      (if h : i.val + 1 < n then X ⟨i.val + 1, h⟩ j else 0) +
      (if h : 0 < i.val then X ⟨i.val - 1, by omega⟩ j else 0) := by
  classical
  rw [Matrix.mul_apply, show (∑ l : Fin n, pathMatrix R n i l * X l j) =
     (∑ l : Fin n, if l.val = i.val + 1 then X l j else 0) +
     (∑ l : Fin n, if l.val + 1 = i.val then X l j else 0) by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      unfold pathMatrix
      split_ifs with h₀ h₁ h₂ h₁ h₂ <;> simp_all <;> omega]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val + 1,h⟩ : Fin n)]
      · simp
      · intro l _ hl
        have hn : l.val ≠ i.val + 1 := fun e => hl (Fin.ext e)
        simp [hn]
      · simp
    · exact Finset.sum_eq_zero (fun l _ => by rcases l with ⟨l, hl⟩; simp only; split_ifs <;> first | rfl | omega)
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
      · simp only [Nat.sub_add_cancel (show 1 ≤ i.val by omega), ite_true]
      · intro l _ hl
        have hn : l.val + 1 ≠ i.val := fun e => hl (Fin.ext (by simp only [Fin.val_mk]; omega))
        simp [hn]
      · simp
    · exact Finset.sum_eq_zero (fun l _ => by split_ifs <;> first | rfl | omega)

theorem mul_path_entry {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (X * pathMatrix R n) i j =
      (if h : j.val + 1 < n then X i ⟨j.val + 1, h⟩ else 0) +
      (if h : 0 < j.val then X i ⟨j.val - 1, by omega⟩ else 0) := by
  have h := path_mul_entry X.transpose j i
  rw [← path_symmetric R n, ← Matrix.transpose_mul] at h
  exact h

end OddGrid

namespace OddGrid

def modTwoMatrix {ι κ : Type*} (A : Matrix ι κ ℤ) : Matrix ι κ (ZMod 2) :=
  A.map (Int.castRingHom (ZMod 2))

end OddGrid

namespace OddGrid

open Matrix

def correctionPhase (i : ℕ) : ZMod 2 := ((i + 1) / 2 : ℕ)

def evenIndex (i : ℕ) : ZMod 2 := if i % 2 = 0 then 1 else 0

theorem charTwo_add_self (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul]
  change ((2 : ℕ) : ZMod 2) * a = 0
  rw [ZMod.natCast_self, zero_mul]

theorem phase_rec (i : ℕ) : correctionPhase (i + 1) = correctionPhase i + evenIndex i := by
  by_cases h : i % 2 = 0
  · have he : (i + 1 + 1) / 2 = (i + 1) / 2 + 1 := by omega
    simp [correctionPhase, evenIndex, h, he, Nat.cast_add]
  · have he : (i + 1 + 1) / 2 = (i + 1) / 2 := by omega
    simp [correctionPhase, evenIndex, h, he]

theorem phase_pair (i : ℕ) : correctionPhase i + correctionPhase (i + 1) = evenIndex i := by
  rw [phase_rec, ← add_assoc, charTwo_add_self, zero_add]

def axialCorrection (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  bandMatrix n correctionPhase (fun i => correctionPhase i + 1)

theorem axial_correction_eq (k : ℕ) (hk : 0 < k) :
    let P := pathMatrix (ZMod 2) (2*k+1)
    let Y := axialCorrection (2*k+1)
    P * Y + Y * P = (P * P) * diagonal (fun i => evenIndex i.val) := by
  dsimp only
  ext i j
  rw [Matrix.add_apply, Matrix.mul_diagonal, path_mul_entry, mul_path_entry, path_mul_entry]
  by_cases hd : i.val = j.val
  · have he : j = i := Fin.ext hd.symm
    subst j
    by_cases hz : i.val = 0
    · have hf : i.val + 1 < 2*k+1 := by omega
      simp [axialCorrection, bandMatrix, pathMatrix, hz, evenIndex,
        correctionPhase]
    · by_cases hf : i.val + 1 < 2*k+1
      · have hp : 0 < i.val := by omega
        simp (disch := omega) only [axialCorrection, bandMatrix, pathMatrix, hf, hp,
          dite_eq_left, ite_eq_left, ite_eq_right, or_true, ite_true]
        calc
          _ = (correctionPhase i.val + correctionPhase i.val) +
            (correctionPhase (i.val - 1) + correctionPhase (i.val - 1)) + (1 + 1) := by ring
          _ = 0 := by simp [charTwo_add_self]
          _ = _ := by rw [charTwo_add_self, zero_mul]
      · have hp : 0 < i.val := by omega
        have hlast : i.val % 2 = 0 := by have := i.isLt; omega
        simp (disch := omega) only [axialCorrection, bandMatrix, pathMatrix, hf, hp,
          dite_eq_left, dite_eq_right, ite_eq_left, ite_eq_right, or_true, ite_true,
          zero_add, one_mul, evenIndex, hlast]
        rw [← add_assoc, charTwo_add_self, zero_add]
  · by_cases hu : i.val + 2 = j.val
    · simp (disch := omega) only [axialCorrection, bandMatrix, pathMatrix,
        dite_eq_left, ite_eq_left, ite_eq_right, dite_eq_ite, ite_self]
      have hpar : j.val % 2 = i.val % 2 := by omega
      simpa [evenIndex, hpar, add_comm] using phase_pair i.val
    · by_cases hl : j.val + 2 = i.val
      · simp (disch := omega) only [axialCorrection, bandMatrix, pathMatrix,
          dite_eq_left, ite_eq_left, ite_eq_right, dite_eq_ite, ite_self]
        simp only [zero_add, add_zero, one_mul]
        calc
          _ = (correctionPhase j.val + correctionPhase (j.val + 1)) + (1 + 1) := by ring
          _ = _ := by rw [phase_pair, charTwo_add_self, add_zero]
      · split_ifs <;> simp (disch := omega) only [axialCorrection, bandMatrix, pathMatrix,
          ite_eq_right, add_zero, zero_mul]

end OddGrid

namespace OddGrid

open Matrix Finset

def signedGrid (R : Type*) [Ring R] (n : ℕ) (d : Fin n → R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  fun a b => (if a.2 = b.2 then pathMatrix R n a.1 b.1 * d a.2 else 0) +
    (if a.1 = b.1 then pathMatrix R n b.2 a.2 else 0)

theorem signedGrid_apply {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → R)
    (X : Matrix (Fin n) (Fin n) R) (a : Fin n × Fin n) :
    (signedGrid R n d *ᵥ (fun b => X b.1 b.2)) a =
      (pathMatrix R n * X * diagonal d + X * pathMatrix R n) a.1 a.2 := by
  classical
  rw [mulVec, dotProduct, Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_apply, Matrix.mul_apply]
  simp only [signedGrid, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _

def verticalSign {n : ℕ} (i : Fin n) : ℤ := if i.val % 2 = 0 then 1 else -1
def intEvenIndex {n : ℕ} (i : Fin n) : ℤ := if i.val % 2 = 0 then 1 else 0

theorem verticalSign_add_one {n : ℕ} (i : Fin n) :
    verticalSign i + 1 = 2 * intEvenIndex i := by
  by_cases h : i.val % 2 = 0 <;> simp [verticalSign, intEvenIndex, h]

def correctionInt (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (axialCorrection n i j).val

theorem modTwo_path (n : ℕ) :
    modTwoMatrix (pathMatrix ℤ n) = pathMatrix (ZMod 2) n := by
  ext i j
  change (↑(pathMatrix ℤ n i j) : ZMod 2) = pathMatrix (ZMod 2) n i j
  unfold pathMatrix
  split_ifs <;> norm_num

theorem modTwo_correction (n : ℕ) :
    modTwoMatrix (correctionInt n) = axialCorrection n := by
  ext i j
  change ((↑(axialCorrection n i j).val : ℤ) : ZMod 2) = axialCorrection n i j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem modTwo_evenDiagonal (n : ℕ) :
    modTwoMatrix (diagonal (@intEvenIndex n)) = diagonal (fun i : Fin n => evenIndex i.val) := by
  ext i j
  change (↑(diagonal (@intEvenIndex n) i j) : ZMod 2) = diagonal (fun i : Fin n => evenIndex i.val) i j
  by_cases h : i = j
  · subst j
    by_cases he : i.val % 2 = 0 <;> simp [intEvenIndex, evenIndex, he]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem modTwo_signDiagonal (n : ℕ) :
    modTwoMatrix (diagonal (@verticalSign n)) = 1 := by
  ext i j
  change (↑(diagonal (@verticalSign n) i j) : ZMod 2) = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) i j
  by_cases h : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    unfold verticalSign
    split_ifs <;> decide
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem signed_grid_first_channel_even_lift (k : ℕ) (hk : 0 < k)
    (a : Fin (2*k+1) × Fin (2*k+1)) :
    let P := pathMatrix ℤ (2*k+1)
    let Y := correctionInt (2*k+1)
    (4 : ℤ) ∣ ((signedGrid ℤ (2*k+1) verticalSign) *ᵥ
      (fun b => P b.1 b.2 - 2 * Y b.1 b.2)) a := by
  dsimp only
  let n := 2*k+1
  let P := pathMatrix ℤ n
  let Y := correctionInt n
  let E := diagonal (@intEvenIndex n)
  let D := diagonal (@verticalSign n)
  let M := P * P * E - (P * Y * D + Y * P)
  have hzero : modTwoMatrix M = 0 := by
    unfold M
    change (Int.castRingHom (ZMod 2)).mapMatrix
      (P * P * E - (P * Y * D + Y * P)) = 0
    simp only [map_sub, map_add, map_mul, RingHom.mapMatrix_apply]
    change modTwoMatrix P * modTwoMatrix P * modTwoMatrix E -
      (modTwoMatrix P * modTwoMatrix Y * modTwoMatrix D +
      modTwoMatrix Y * modTwoMatrix P) = 0
    simp only [P, Y, E, D, modTwo_path, modTwo_correction, modTwo_evenDiagonal,
      modTwo_signDiagonal, Matrix.mul_one, sub_eq_zero]
    exact (axial_correction_eq k hk).symm
  have hzero_a : ((M a.1 a.2 : ℤ) : ZMod 2) = 0 :=
    congrArg (fun X : Matrix (Fin n) (Fin n) (ZMod 2) => X a.1 a.2) hzero
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hzero_a
  have hb : (P * P * D + P * P) a.1 a.2 = 2 * (P * P * E) a.1 a.2 := by
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
    calc
      _ = (P * P) a.1 a.2 * (verticalSign a.2 + 1) := by ring
      _ = _ := by rw [verticalSign_add_one]; ring
  have he : (fun b : Fin n × Fin n => P b.1 b.2 - 2 * Y b.1 b.2) =
      (fun b => P b.1 b.2) - (2 : ℤ) • (fun b => Y b.1 b.2) := rfl
  change (4 : ℤ) ∣ (signedGrid ℤ n verticalSign *ᵥ
    (fun b => P b.1 b.2 - 2 * Y b.1 b.2)) a
  rw [he, Matrix.mulVec_sub, Matrix.mulVec_smul]
  change (4 : ℤ) ∣ (signedGrid ℤ n verticalSign *ᵥ (fun b => P b.1 b.2)) a -
    2 * (signedGrid ℤ n verticalSign *ᵥ (fun b => Y b.1 b.2)) a
  rw [signedGrid_apply, signedGrid_apply]
  change (4 : ℤ) ∣ (P * P * D + P * P) a.1 a.2 - 2 * (P * Y * D + Y * P) a.1 a.2
  rw [hb]
  refine ⟨d, ?_⟩
  rw [← mul_sub]
  change 2 * M a.1 a.2 = _
  rw [hd]
  ring

end OddGrid

namespace OddGrid

open Matrix Finset

def axialRay {n : ℕ} (k c : ℕ) (a b : Fin n × Fin n) : Prop :=
  a.2 = b.2 ∧ c < a.2.val ∧
    ((a.1.val = k ∧ b.1.val + 1 = k) ∨ (b.1.val = k ∧ a.1.val + 1 = k))

instance {n : ℕ} (k c : ℕ) (a b : Fin n × Fin n) : Decidable (axialRay k c a b) := by
  unfold axialRay
  infer_instance

def repairedGrid {n : ℕ} (k c : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ :=
  fun a b => if axialRay k c a b then -(signedGrid ℤ n verticalSign a b)
    else signedGrid ℤ n verticalSign a b

theorem signed_grid_modTwo {n : ℕ} (a b : Fin n × Fin n) :
    (2 : ℤ) ∣ signedGrid ℤ n verticalSign a b - gridMatrix ℤ n a b := by
  unfold signedGrid gridMatrix
  by_cases hc : a.2 = b.2
  · simp only [hc, ite_true, add_sub_add_right_eq_sub]
    by_cases h : b.2.val % 2 = 0
    · simp [verticalSign, h]
    · refine ⟨-(pathMatrix ℤ n a.1 b.1), ?_⟩
      simp only [verticalSign, h, ite_false]
      ring
  · simp [hc]

theorem repaired_grid_modTwo {n : ℕ} (k c : ℕ) (a b : Fin n × Fin n) :
    (2 : ℤ) ∣ repairedGrid k c a b - gridMatrix ℤ n a b := by
  by_cases h : axialRay k c a b
  · have he := dvd_add (signed_grid_modTwo a b)
      (dvd_mul_right (2 : ℤ) (-(signedGrid ℤ n verticalSign a b)))
    simpa only [repairedGrid, ite_eq_left h] using (show
      (2 : ℤ) ∣ -(signedGrid ℤ n verticalSign a b) - gridMatrix ℤ n a b from by
        convert he using 1
        ring)
  · simpa only [repairedGrid, ite_eq_right h] using signed_grid_modTwo a b

theorem correctionInt_zero_off_band {n : ℕ} (u v : Fin n)
    (h : ¬(u.val + 1 = v.val ∨ v.val + 1 = u.val)) :
    correctionInt n u v = 0 := by
  have hu : u.val + 1 ≠ v.val := fun e => h (Or.inl e)
  have hv : v.val + 1 ≠ u.val := fun e => h (Or.inr e)
  simp [correctionInt, axialCorrection, bandMatrix, hu, hv]

theorem repaired_grid_lift (k c : ℕ) (hk : 0 < k) (hc : k + 2 ≤ c)
    (a : Fin (2*k+1) × Fin (2*k+1)) :
    let n := 2*k+1
    let w := fun b : Fin n × Fin n => pathMatrix ℤ n b.1 b.2 - 2 * correctionInt n b.1 b.2
    (4 : ℤ) ∣ ∑ b : {b : Fin n × Fin n // White b}, repairedGrid k c a b.val * w b.val := by
  dsimp only
  let n := 2*k+1
  let w := fun b : Fin n × Fin n => pathMatrix ℤ n b.1 b.2 - 2 * correctionInt n b.1 b.2
  have hw {b : Fin n × Fin n} (h : ¬(b.1.val + 1 = b.2.val ∨ b.2.val + 1 = b.1.val)) : w b = 0 := by
    simp [w, pathMatrix, h, correctionInt_zero_off_band _ _ h]
  have hs : (∑ b : {b : Fin n × Fin n // White b}, repairedGrid k c a b.val * w b.val) =
      ∑ b : {b : Fin n × Fin n // White b}, signedGrid ℤ n verticalSign a b.val * w b.val := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : axialRay k c a b.val
    · obtain ⟨he, hr, hp⟩ := h
      have hh : a.2.val = b.val.2.val := congrArg Fin.val he
      have hz : w b.val = 0 := hw (by
        rcases hp with ⟨_, h⟩ | ⟨h, _⟩ <;> omega)
      rw [hz, mul_zero, mul_zero]
    · rw [repairedGrid, ite_eq_right h]
  have hfull : (∑ b : {b : Fin n × Fin n // White b}, signedGrid ℤ n verticalSign a b.val * w b.val) =
      ∑ b : Fin n × Fin n, signedGrid ℤ n verticalSign a b * w b := by
    classical
    let f := fun b => signedGrid ℤ n verticalSign a b * w b
    calc
      _ = ∑ b ∈ Finset.univ.filter White, f b := by
        symm
        apply Finset.sum_subtype
        simp
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro b _ hb
        have hwb : ¬White b := by simpa using hb
        have hpar : b.1.val % 2 = b.2.val % 2 := by simpa [White] using hwb
        change signedGrid ℤ n verticalSign a b * w b = _
        rw [hw (by omega), mul_zero]
  change (4 : ℤ) ∣ ∑ b : {b : Fin n × Fin n // White b}, repairedGrid k c a b.val * w b.val
  rw [hs, hfull]
  exact signed_grid_first_channel_even_lift k hk a

/-- For a noncentral axial hole placed on the east side, the ray-repaired
matrix has the extra power of two. The indexing of the retained rows is arbitrary. -/
theorem repaired_axial_det (k c : ℕ) (hk : 0 < k) (hc : k + 2 ≤ c)
    (coord : {b : Fin (2*k+1) × Fin (2*k+1) // White b} → Fin (2*k+1) × Fin (2*k+1)) :
    (2 : ℤ)^(k + 1) ∣ (Matrix.of (fun i b => repairedGrid k c (coord i) b.val)).det := by
  let W := {b : Fin (2*k+1) × Fin (2*k+1) // White b}
  let A : Matrix W W ℤ := fun i b => repairedGrid k c (coord i) b.val
  let a₀ : Fin k := ⟨0, hk⟩
  obtain ⟨B, hb, hcol⟩ := exists_pivot_change (whitePivot k) (whiteChannelVector k)
    (whiteChannelVector_pivot k)
  let coeff : W → ℤ := Pi.single (whitePivot k a₀) 1
  let corr : W → ℤ := fun b => correctionInt (2*k+1) b.val.1 b.val.2
  have hcoeff : Odd (coeff (whitePivot k a₀)) := by simp [coeff]
  have he (a : Fin k) (i : W) : (2 : ℤ) ∣ (A * B) i (whitePivot k a) := by
    have hh := signed_grid_two_dvd_mulVec A coord (fun i b => repaired_grid_modTwo k c (coord i) b.val)
      (j := 2*a.val+1) (by omega) i
    change (2 : ℤ) ∣ (A *ᵥ whiteChannelVector k a) i at hh
    rw [← hcol a] at hh
    exact hh
  have hl (i : W) : (4 : ℤ) ∣ (A *ᵥ (B *ᵥ coeff - (2 : ℤ) • corr)) i := by
    have hh := repaired_grid_lift k c hk hc (coord i)
    dsimp only at hh
    have hv : B *ᵥ coeff = fun b : W => pathMatrix ℤ (2*k+1) b.val.1 b.val.2 := by
      change B *ᵥ (Pi.single (whitePivot k a₀) 1) = _
      rw [Matrix.mulVec_single_one, hcol a₀]
      rfl
    rw [hv]
    exact hh
  have h := pow_two_succ_dvd_det_of_lifted_column A B hb (whitePivot k) a₀ coeff corr hcoeff he hl
  change (2 : ℤ)^(k + 1) ∣ A.det
  simpa only [Fintype.card_fin] using h

end OddGrid
