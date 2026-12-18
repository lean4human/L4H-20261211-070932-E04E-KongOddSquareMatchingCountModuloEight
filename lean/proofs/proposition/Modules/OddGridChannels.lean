import Mathlib

namespace OddGrid

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Divisibility of each column contributes a factor to the determinant. -/
theorem product_dvd_det_of_columns (A : Matrix ι ι ℤ) (d : ι → ℤ)
    (h : ∀ j i, d j ∣ A i j) : (∏ j, d j) ∣ A.det := by
  classical
  let B : Matrix ι ι ℤ := fun i j => (h j i).choose
  have he : A = B * diagonal d := by
    ext i j
    rw [mul_diagonal]
    simpa only [B,mul_comm] using (h j i).choose_spec
  rw [he,det_mul,det_diagonal]
  exact dvd_mul_left _ _

/-- If an odd-determinant change of columns exhibits powers of two, their
product divides the original determinant as well. -/
theorem pow_two_dvd_det_of_odd_columns (A B : Matrix ι ι ℤ) (e : ι → ℕ)
    (hb : Odd B.det) (h : ∀ j i, (2:ℤ)^e j ∣ (A*B) i j) :
    (2:ℤ)^(∑ j, e j) ∣ A.det := by
  have hh := product_dvd_det_of_columns (A*B) (fun j => (2:ℤ)^e j) h
  rw [Finset.prod_pow_eq_pow_sum,det_mul] at hh
  have hv : IsCoprime (2:ℤ) B.det := by
    obtain ⟨n,hn⟩ := hb
    exact ⟨-n,1,by rw [hn]; ring⟩
  have hpow : IsCoprime ((2:ℤ)^(∑ j, e j)) B.det := hv.pow_left
  exact hpow.dvd_of_dvd_mul_right hh

end OddGrid

namespace OddGrid

open Matrix

def pathMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0

def basisAt (R : Type*) [Zero R] [One R] (n j : ℕ) : Fin n → R :=
  fun i => if i.val=j then 1 else 0

theorem basisAt_eq_single (R : Type*) [Zero R] [One R] {n j : ℕ} (hj : j<n) :
    basisAt R n j = Pi.single (⟨j,hj⟩ : Fin n) 1 := by
  funext i
  by_cases hi : i.val=j
  · have he : i=(⟨j,hj⟩ : Fin n) := Fin.ext hi
    subst i
    simp [basisAt]
  · have hn : i ≠ (⟨j,hj⟩ : Fin n) := fun h => hi (congrArg Fin.val h)
    simp [basisAt,hi,Pi.single_eq_of_ne hn]

theorem path_mul_basis (R : Type*) [Ring R] {n j : ℕ} (hj : j<n) :
    (pathMatrix R n)*ᵥ(basisAt R n j) =
      basisAt R n (j+1) + (if j=0 then 0 else basisAt R n (j-1)) := by
  rw [basisAt_eq_single R hj,Matrix.mulVec_single_one]
  funext i
  by_cases hz : j=0
  · rw [ite_eq_left hz,add_zero]
    change (if i.val+1=j ∨ j+1=i.val then (1:R) else 0) =
      (if i.val=j+1 then 1 else 0)
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right hz]
    change (if i.val+1=j ∨ j+1=i.val then (1:R) else 0) =
      (if i.val=j+1 then 1 else 0) + (if i.val=j-1 then 1 else 0)
    split_ifs <;> first | (simp; done) | omega

/-- The path polynomials F₀=1, F₁=P, Fⱼ₊₂=P Fⱼ₊₁−Fⱼ. -/
def pathChannel (R : Type*) [Ring R] (n : ℕ) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | 1 => pathMatrix R n
  | j+2 => pathMatrix R n * pathChannel R n (j+1) - pathChannel R n j

theorem channel_at_start (R : Type*) [Ring R] (n : ℕ) :
    ∀ j<n, (pathChannel R n j)*ᵥ(basisAt R n 0) = basisAt R n j := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro _; simp [pathChannel]
  | one =>
    intro hj
    have hzero : 0<n := by omega
    simp [pathChannel,path_mul_basis R hzero]
  | more j ih₀ ih₁ =>
    intro hn
    rw [pathChannel,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,
      ih₁ (by omega),ih₀ (by omega),path_mul_basis R (show j+1<n by omega)]
    simp

theorem channel_commute (R : Type*) [Ring R] (n : ℕ) :
    ∀ j, Commute (pathMatrix R n) (pathChannel R n j) := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => exact Commute.one_right _
  | one => exact Commute.refl _
  | more j ih₀ ih₁ =>
    exact (Commute.refl _ |>.mul_right ih₁).sub_right ih₀

end OddGrid

namespace OddGrid

open Matrix

theorem channel_parity {R : Type*} [Ring R] (n : ℕ) :
    ∀ (j : ℕ) (a b : Fin n), (a.val+b.val)%2≠j%2 → pathChannel R n j a b=0 := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro a b h
    have hn : a≠b := by intro e; subst b; apply h; omega
    simp [pathChannel,Matrix.one_apply_ne hn]
  | one =>
    intro a b h
    have ha : ¬(a.val+1=b.val ∨ b.val+1=a.val) := by
      intro e
      apply h
      rcases e with e | e <;> omega
    simp [pathChannel,pathMatrix,ha]
  | more j ih0 ih1 =>
    intro a b h
    have hz : pathChannel R n j a b=0 := ih0 a b (by omega)
    rw [pathChannel,Matrix.sub_apply,hz,sub_zero,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : a.val+1=x.val ∨ x.val+1=a.val
    · have hh : (x.val+b.val)%2≠(j+1)%2 := by
        rcases hx with e | e <;> omega
      rw [ih1 x b hh,mul_zero]
    · simp [pathMatrix,hx]

theorem channel_first_column {R : Type*} [Ring R] {n : ℕ} (hn : 0<n) (j a : Fin n) :
    pathChannel R n j.val a ⟨0,hn⟩ = if a=j then 1 else 0 := by
  have hh := congrFun (channel_at_start R n j.val j.isLt) a
  rw [basisAt_eq_single R hn,Matrix.mulVec_single_one,Matrix.col_apply] at hh
  simpa [basisAt,Fin.ext_iff] using hh

end OddGrid

namespace OddGrid

open Matrix Finset

def White {n : ℕ} (x : Fin n × Fin n) : Prop := x.1.val % 2 ≠ x.2.val % 2

instance {n : ℕ} : DecidablePred (@White n) := fun _ => inferInstanceAs (Decidable (_ ≠ _))

/-- Grid adjacency over a ring, as the sum of the two path operators. -/
def gridMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  fun a b => (if a.2 = b.2 then pathMatrix R n a.1 b.1 else 0) +
    (if a.1 = b.1 then pathMatrix R n b.2 a.2 else 0)

theorem grid_apply_channel {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (a : Fin n × Fin n) :
    (gridMatrix R n *ᵥ (fun b => X b.1 b.2)) a =
      (pathMatrix R n * X + X * pathMatrix R n) a.1 a.2 := by
  classical
  rw [mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [gridMatrix, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _

theorem odd_channel_support {R : Type*} [Ring R] {n j : ℕ}
    (hj : j % 2 = 1) {a : Fin n × Fin n} (ha : ¬White a) :
    pathChannel R n j a.1 a.2 = 0 := by
  apply channel_parity
  simp only [White, not_not] at ha
  omega

theorem odd_channel_mulVec_restrict {R : Type*} [CommRing R] {n j : ℕ}
    (hj : j % 2 = 1) (a : Fin n × Fin n) :
    (∑ b : {b : Fin n × Fin n // White b},
      gridMatrix R n a b.val * pathChannel R n j b.val.1 b.val.2) =
        (2 : R) * (pathMatrix R n * pathChannel R n j) a.1 a.2 := by
  classical
  let f := fun b : Fin n × Fin n =>
    gridMatrix R n a b * pathChannel R n j b.1 b.2
  calc
    _ = ∑ b ∈ Finset.univ.filter White, f b := by
      symm
      apply Finset.sum_subtype
      simp
    _ = ∑ b, f b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hw : ¬White b := by simpa using hb
      simp only [f, odd_channel_support hj hw, mul_zero]
    _ = _ := by
      change (gridMatrix R n *ᵥ (fun b => pathChannel R n j b.1 b.2)) a = _
      rw [grid_apply_channel, ← (channel_commute R n j).eq, Matrix.add_apply, two_mul]

end OddGrid

namespace OddGrid

open Matrix

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Vectors with distinct unit pivots can replace their columns in the
identity to give an integral basis. -/
theorem exists_pivot_change (p : α ↪ ι) (v : α → ι → ℤ)
    (hv : ∀ a b : α, v a (p b) = if p b = p a then 1 else 0) :
    ∃ B : Matrix ι ι ℤ, Odd B.det ∧ ∀ a, B.col (p a) = v a := by
  classical
  let C : Matrix ι ι ℤ := fun i j =>
    if h : j ∈ Set.range p then v h.choose i - (1 : Matrix ι ι ℤ) i j else 0
  have hc₁ (i : ι) (hi : i ∈ Set.range p) (j : ι) : C i j = 0 := by
    obtain ⟨b, rfl⟩ := hi
    unfold C
    split_ifs with h
    · rw [hv, h.choose_spec, Matrix.one_apply, sub_self]
    · rfl
  have hc₂ {j : ι} (hj : j ∉ Set.range p) (i : ι) : C i j = 0 := dite_eq_right hj
  have hsq : C * C = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l ∈ Set.range p
    · rw [hc₁ l hl j, mul_zero]
    · rw [hc₂ hl i, zero_mul]
  let B := 1 + C
  have hprod : B * (1 - C) = 1 := by
    simp [B, mul_sub, add_mul, hsq]
  have hdet : B.det * (1 - C).det = 1 := by
    rw [← Matrix.det_mul, hprod, Matrix.det_one]
  have hb : Odd B.det := by
    rw [Int.odd_iff]
    have hmod := congrArg (fun n : ℤ => n % 2) hdet
    change (B.det * (1 - C).det) % 2 = (1 : ℤ) % 2 at hmod
    rw [Int.mul_emod] at hmod
    by_contra hn
    have hz : B.det % 2 = 0 := by omega
    simp [hz] at hmod
  have hcol (a : α) : B.col (p a) = v a := by
    funext i
    let h : p a ∈ Set.range p := ⟨a, rfl⟩
    have he : h.choose = a := p.injective h.choose_spec
    change (1 : Matrix ι ι ℤ) i (p a) + C i (p a) = _
    change (1 : Matrix ι ι ℤ) i (p a) +
      (if h : p a ∈ Set.range p then v h.choose i - (1 : Matrix ι ι ℤ) i (p a) else 0) = _
    rw [dite_eq_left h, he]
    ring
  exact ⟨B, hb, hcol⟩

theorem pow_two_dvd_det_of_selected_columns (A B : Matrix ι ι ℤ) (hb : Odd B.det)
    (p : α ↪ ι) (e : α → ℕ) (hd : ∀ a i, (2 : ℤ)^e a ∣ (A*B) i (p a)) :
    (2 : ℤ)^(∑ a, e a) ∣ A.det := by
  classical
  let f : ι → ℕ := fun j => if h : j ∈ Set.range p then e h.choose else 0
  have hf (a : α) : f (p a) = e a := by
    let h : p a ∈ Set.range p := ⟨a, rfl⟩
    have he : h.choose = a := p.injective h.choose_spec
    simp only [f, dite_eq_left h, he]
  have hsum : (∑ j, f j) = ∑ a, e a := by
    calc
      _ = ∑ j ∈ Finset.univ.map p, f j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have hn : j ∉ Set.range p := by simpa using hj
        exact dite_eq_right hn
      _ = _ := by simp [hf]
  rw [← hsum]
  apply pow_two_dvd_det_of_odd_columns A B f hb
  intro j i
  by_cases h : j ∈ Set.range p
  · change (2 : ℤ)^(if h : j ∈ Set.range p then e h.choose else 0) ∣ (A * B) i j
    rw [dite_eq_left h]
    have he := hd h.choose i
    rw [h.choose_spec] at he
    exact he
  · simp only [f, dite_eq_right h, pow_zero, one_dvd]

/-- Kernel vectors with distinct unit pivots supply individual factors. -/
theorem pow_two_dvd_det_of_pivots (A : Matrix ι ι ℤ) (p : α ↪ ι)
    (v : α → ι → ℤ) (hv : ∀ a b : α, v a (p b) = if p b = p a then 1 else 0)
    (e : α → ℕ) (hd : ∀ a i, (2 : ℤ)^e a ∣ (A *ᵥ v a) i) :
    (2 : ℤ)^(∑ a, e a) ∣ A.det := by
  obtain ⟨B, hb, hcol⟩ := exists_pivot_change p v hv
  apply pow_two_dvd_det_of_selected_columns A B hb p e
  intro a i
  have hh := hd a i
  rw [← hcol a] at hh
  simpa only [Matrix.mulVec, dotProduct, Matrix.col_apply, Matrix.mul_apply] using hh

end OddGrid

namespace OddGrid

open Matrix Finset

def whitePivot (k : ℕ) : Fin k ↪ {b : Fin (2*k+1) × Fin (2*k+1) // White b} where
  toFun a := ⟨(⟨2*a.val+1, by have := a.isLt; omega⟩, ⟨0, by omega⟩), by simp [White]⟩
  inj' a b h := by
    have he := congrArg (fun q : {b : Fin (2*k+1) × Fin (2*k+1) // White b} =>
      q.val.1.val) h
    apply Fin.ext
    change 2*a.val+1 = 2*b.val+1 at he
    omega

theorem signed_grid_two_dvd_mulVec {n : ℕ} {ι : Type*} [Fintype ι]
    (A : Matrix ι {b : Fin n × Fin n // White b} ℤ)
    (coord : ι → Fin n × Fin n)
    (hA : ∀ i b, (2 : ℤ) ∣ A i b - gridMatrix ℤ n (coord i) b.val)
    {j : ℕ} (hj : j % 2 = 1) (i : ι) :
    (2 : ℤ) ∣ (A *ᵥ (fun b => pathChannel ℤ n j b.val.1 b.val.2)) i := by
  classical
  let c : {b : Fin n × Fin n // White b} → ℤ := fun b => pathChannel ℤ n j b.val.1 b.val.2
  have he := odd_channel_mulVec_restrict (R := ℤ) hj (coord i)
  have hgrid : (2 : ℤ) ∣ ∑ b, gridMatrix ℤ n (coord i) b.val * c b := by
    exact ⟨_, he⟩
  have hd : (2 : ℤ) ∣ ∑ b, (A i b - gridMatrix ℤ n (coord i) b.val) * c b :=
    Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left (hA i b) _
  simp only [sub_mul, Finset.sum_sub_distrib] at hd
  simpa only [Matrix.mulVec, dotProduct, c, sub_add_cancel] using dvd_add hd hgrid

def whiteChannelVector (k : ℕ) (a : Fin k)
    (b : {b : Fin (2*k+1) × Fin (2*k+1) // White b}) : ℤ :=
  pathChannel ℤ (2*k+1) (2*a.val+1) b.val.1 b.val.2

theorem whiteChannelVector_pivot (k : ℕ) (a b : Fin k) :
    whiteChannelVector k a (whitePivot k b) = if whitePivot k b = whitePivot k a then 1 else 0 := by
  have ha : 2*a.val+1 < 2*k+1 := by have := a.isLt; omega
  have hb : 2*b.val+1 < 2*k+1 := by have := b.isLt; omega
  change pathChannel ℤ (2*k+1) (2*a.val+1) ⟨2*b.val+1,hb⟩ ⟨0,by omega⟩ = _
  rw [show 2*a.val+1 = (⟨2*a.val+1,ha⟩ : Fin (2*k+1)).val from rfl, channel_first_column]
  by_cases h : b = a
  · subst b
    simp
  · have hne : (⟨2*b.val+1,hb⟩ : Fin (2*k+1)) ≠ ⟨2*a.val+1,ha⟩ := by
      intro he
      apply h
      apply Fin.ext
      have hv := congrArg Fin.val he
      change 2*b.val+1 = 2*a.val+1 at hv
      omega
    simp [hne, (whitePivot k).injective.ne h]
/-- The square matrix of any signed grid with one black row deleted has
the base power of two once its rows are indexed by the white cells. -/
theorem signed_odd_grid_det_base (k : ℕ)
    (A : Matrix {b : Fin (2*k+1) × Fin (2*k+1) // White b}
      {b : Fin (2*k+1) × Fin (2*k+1) // White b} ℤ)
    (coord : {b : Fin (2*k+1) × Fin (2*k+1) // White b} → Fin (2*k+1) × Fin (2*k+1))
    (hA : ∀ i b, (2 : ℤ) ∣ A i b - gridMatrix ℤ (2*k+1) (coord i) b.val) :
    (2 : ℤ)^k ∣ A.det := by
  have hd (a : Fin k) (i) : (2 : ℤ) ^ (fun _ : Fin k => 1) a ∣ (A *ᵥ whiteChannelVector k a) i := by
    change (2 : ℤ) ^ 1 ∣ (A *ᵥ (fun b => pathChannel ℤ (2*k+1) (2*a.val+1) b.val.1 b.val.2)) i
    rw [pow_one]
    exact signed_grid_two_dvd_mulVec A coord hA
      (j := 2*a.val+1) (by omega) i
  simpa using pow_two_dvd_det_of_pivots A (whitePivot k) (whiteChannelVector k) (whiteChannelVector_pivot k) (fun _ => 1) hd

end OddGrid
