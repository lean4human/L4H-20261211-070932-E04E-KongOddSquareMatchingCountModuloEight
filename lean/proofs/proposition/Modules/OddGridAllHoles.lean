import OddGridSigning

namespace OddGrid

open Matrix Equiv Equiv.Perm Finset PositionedDomino

noncomputable def anyRepairedMatrix {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h) :
    Matrix (WhiteCells (2*k+1)) (WhiteCells (2*k+1)) ℤ :=
  Matrix.of (fun i b => repairedGrid h.1.val h.2.val (e i).val b.val)

theorem any_repaired_domino_weight {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (d : PositionedDomino (2*k+1)) :
    repairedGrid h.1.val h.2.val d.startCell d.endCell = (-1 : ℤ)^repairExponent h d := by
  let i : Fin (2*k+1) := ⟨d.row,d.row_lt⟩
  let j : Fin (2*k+1) := ⟨d.col,d.col_lt⟩
  by_cases hv : d.vertical = true
  · have hib : i.val+1 < 2*k+1 := by simpa [i,hv] using d.row_bound
    have hi : d.endCell = ((⟨i.val+1,hib⟩ : Fin (2*k+1)),j) := by
      exact Prod.ext (Fin.ext (by simp [i,PositionedDomino.endCell,endRow,hv])) (Fin.ext (by simp [j,PositionedDomino.endCell,endCol,hv]))
    rw [hi, show d.startCell = (i,j) from rfl, repairedGrid_vertical i j hib, verticalSign_pow]
    have hcond : (i.val+1=h.1.val ∧ h.2.val<j.val) ↔
        h.1.val=d.endRow ∧ h.2.val<d.col := by
      simp [i, j, endRow, hv, eq_comm]
    simp only [repairExponent, hv, ite_true, inRowPrefix, pow_add, hcond]
    by_cases hq : h.1.val=d.endRow ∧ h.2.val<d.col <;> simp [hq, j]
  · have hv' : d.vertical = false := Bool.eq_false_iff.mpr hv
    have hjb : j.val+1 < 2*k+1 := by simpa [j,hv'] using d.col_bound
    have hj : d.endCell = (i,(⟨j.val+1,hjb⟩ : Fin (2*k+1))) := by
      exact Prod.ext (Fin.ext (by simp [i,PositionedDomino.endCell,endRow,hv'])) (Fin.ext (by simp [j,PositionedDomino.endCell,endCol,hv']))
    rw [hj, show d.startCell = (i,j) from rfl, repairedGrid_horizontal i j hjb]
    simp [repairExponent, hv']

theorem any_matching_weight_exponent {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h)
    (he : ∀ w, puncturedRelation (e w) w) :
    (∏ w : WhiteCells (2*k+1), repairedGrid h.1.val h.2.val (e w).val w.val) =
      (-1 : ℤ)^(∑ w : WhiteCells (2*k+1), repairExponent h (matchingDomino e he w)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro w _
  have hh := any_repaired_domino_weight (h := h) (matchingDomino e he w)
  rcases matchingDomino_endpoints e he w with hw | hw
  · rwa [hw.1,hw.2] at hh
  · rwa [hw.1,hw.2,repairedGrid_symm h.1.val h.2.val w.val (e w).val] at hh

theorem any_signed_matching_term {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)} (hh : ¬White h)
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h)
    (p : Perm (WhiteCells (2*k+1))) (hp : ∀ w, puncturedRelation (e (p w)) w) :
    let d := matchingDomino (p.trans e) hp
    let B := orderedSignature (matchingEnumeration hh e)
    (sign p : ℤ) * (∏ w, anyRepairedMatrix e (p w) w) = (B : ℤ) * (-1 : ℤ)^(∑ w, (d w).start) := by
  dsimp only
  let A := ∑ w : WhiteCells (2*k+1), (matchingDomino (p.trans e) hp w).start
  let E := ∑ w : WhiteCells (2*k+1), repairExponent h (matchingDomino (p.trans e) hp w)
  let B := orderedSignature (matchingEnumeration hh e)
  have hW : (∏ w, anyRepairedMatrix e (p w) w) = (-1 : ℤ)^E :=
    any_matching_weight_exponent (p.trans e) hp
  have h := matching_signature_exponent hh (p.trans e) hp
  dsimp only at h
  rw [matching_signature_twist] at h
  change ((sign p * B : ℤˣ) : ℤ) = (-1 : ℤ)^(A+E) at h
  rw [Units.val_mul, pow_add] at h
  have hs : (B : ℤ) * B = 1 := int_unit_mul_self B
  have he : (-1 : ℤ)^E * (-1 : ℤ)^E = 1 := by rw [← mul_pow]; simp
  change (sign p : ℤ) * (∏ w, anyRepairedMatrix e (p w) w) = (B : ℤ) * (-1 : ℤ)^A
  rw [hW]
  calc
    _ = (B : ℤ) * (((sign p : ℤ) * B) * (-1 : ℤ)^E) := by
      calc
        _ = ((B : ℤ) * B) * ((sign p : ℤ) * (-1 : ℤ)^E) := by rw [hs, one_mul]
        _ = _ := by ring
    _ = _ := by rw [h]; rw [mul_assoc, he, mul_one]

theorem any_uniform_sign {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)} (hh : ¬White h)
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h) :
    ∃ s : ℤ, s.natAbs = 1 ∧ ∀ p : Perm (WhiteCells (2*k+1)),
      (∀ w, puncturedRelation (e (p w)) w) →
      (sign p : ℤ) * (∏ w, anyRepairedMatrix e (p w) w) = s := by
  classical
  by_cases hex : ∃ p : Perm (WhiteCells (2*k+1)), ∀ w, puncturedRelation (e (p w)) w
  · obtain ⟨p₀,h₀⟩ := hex
    let d₀ := matchingDomino (p₀.trans e) h₀
    let B := orderedSignature (matchingEnumeration hh e)
    let A := ∑ w : WhiteCells (2*k+1), (d₀ w).start
    refine ⟨(B : ℤ) * (-1 : ℤ)^A, ?_, ?_⟩
    · simp [Int.natAbs_mul, Int.natAbs_pow]
    · intro p hp
      have hterm := any_signed_matching_term hh e p hp
      dsimp only at hterm
      let d := matchingDomino (p.trans e) hp
      let C := ∑ w : WhiteCells (2*k+1), (d w).start
      have hpar : C % 2 = A % 2 := matching_early_parity hh (p.trans e) (p₀.trans e) hp h₀
      have he : (-1 : ℤ)^C = (-1 : ℤ)^A :=
        (neg_one_pow_eq_pow_mod_two C).trans
          ((congrArg (fun n => (-1 : ℤ)^n) hpar).trans (neg_one_pow_eq_pow_mod_two A).symm)
      change (sign p : ℤ) * (∏ w, anyRepairedMatrix e (p w) w) = (B : ℤ) * (-1 : ℤ)^C at hterm
      rw [he] at hterm
      exact hterm
  · exact ⟨1, rfl, fun p hp => False.elim (hex ⟨p,hp⟩)⟩

theorem black_hole_base_count (k : ℕ) (h : Fin (2*k+1) × Fin (2*k+1))
    (hh : ¬White h) : (2 : ℕ)^k ∣ gridMatchingCount h := by
  classical
  let r := @puncturedRelation (2*k+1) h
  have hcard : gridMatchingCount h = Nat.card {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
    Nat.card_congr (perfectMatchingIso (puncturedGridIso h hh))
  rw [hcard]
  by_cases he : Nonempty {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching}
  · obtain ⟨M⟩ := he
    let e := (bijectionOfMatching M).val
    let A := anyRepairedMatrix e
    obtain ⟨s, hs, hp⟩ := any_uniform_sign hh e
    have hz (a b : WhiteCells (2*k+1)) (hn : ¬r (e a) b) : A a b = 0 :=
      repairedGrid_zero _ _ hn
    rw [← natAbs_det_eq_matching_count r e A s hs hz hp]
    have hd : (2 : ℤ)^k ∣ A.det :=
      signed_odd_grid_det_base k A (fun i => (e i).val)
        (fun i b => repaired_grid_modTwo h.1.val h.2.val (e i).val b.val)
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow] at hd'
    exact hd'
  · have : IsEmpty {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
      not_nonempty_iff.mp he
    simp

end OddGrid

namespace OddGrid

open Finset

theorem alternating_odd_sum (k : ℕ) : (∑ i : Fin (2*k+1), verticalSign i) = 1 := by
  let a : ℕ → ℤ := fun i => if i % 2 = 0 then 1 else -1
  change (∑ i : Fin (2*k+1), a i.val) = 1
  rw [Fin.sum_univ_eq_sum_range]
  induction k with
  | zero => simp [a]
  | succ k ih =>
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    unfold a
    have h₁ : (2*k+1)%2=1 := by omega
    have h₂ : (2*k+1+1)%2=0 := by omega
    simp [h₁,h₂]

def checkerSign {n : ℕ} (b : Fin n × Fin n) : ℤ := verticalSign b.1 * verticalSign b.2

theorem checkerSign_white {n : ℕ} (b : Fin n × Fin n) (h : White b) : checkerSign b = -1 := by
  unfold White at h
  unfold checkerSign verticalSign
  split_ifs <;> first | decide | omega

theorem checkerSign_black {n : ℕ} (b : Fin n × Fin n) (h : ¬White b) : checkerSign b = 1 := by
  simp only [White, not_not] at h
  unfold checkerSign verticalSign
  split_ifs <;> first | decide | omega

theorem checkerSign_adj {n : ℕ} {a b : Fin n × Fin n} (h : (squareGrid n).Adj a b) :
    checkerSign b = -checkerSign a := by
  by_cases ha : White a
  · rw [checkerSign_white a ha, checkerSign_black b ((squareGrid_color h).mp ha)]
    decide
  · have hb : White b := by by_contra hn; exact ha ((squareGrid_color h).mpr hn)
    rw [checkerSign_black a ha, checkerSign_white b hb]

theorem white_hole_count_zero (k : ℕ) (h : Fin (2*k+1) × Fin (2*k+1)) (hh : White h) :
    gridMatchingCount h = 0 := by
  classical
  let n := 2*k+1
  let V := {b : Fin n × Fin n // b ≠ h}
  let f : V → ℤ := fun b => checkerSign b.val
  have hfull : (∑ b : Fin n × Fin n, checkerSign b) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ i : Fin (2*k+1), verticalSign i * (∑ j : Fin (2*k+1), verticalSign j) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.mul_sum Finset.univ (fun j : Fin (2*k+1) => verticalSign j) (verticalSign i)).symm
      _ = _ := by rw [alternating_odd_sum]; simpa only [mul_one] using alternating_odd_sum k
  have hcard : (∑ b : V, f b) = ∑ b ∈ Finset.univ.erase h, checkerSign b := by
    symm
    apply Finset.sum_subtype
    simp
  have hS : (∑ b : V, f b) = 2 := by
    have hpart := Finset.sum_erase_add Finset.univ checkerSign (Finset.mem_univ h)
    rw [← hcard, hfull, checkerSign_white h hh] at hpart
    omega
  by_contra hnot
  have hn : Nonempty {M : (puncturedGrid h).Subgraph // M.IsPerfectMatching} := by
    by_contra hempty
    have := not_nonempty_iff.mp hempty
    exact hnot Nat.card_of_isEmpty
  obtain ⟨⟨M, hM⟩⟩ := hn
  have hex (v : V) := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM v
  let g : V → V := fun v => (hex v).choose
  have hg (v : V) : M.Adj v (g v) := (hex v).choose_spec.1
  have hgg : Function.Involutive g := fun v =>
    ((hex (g v)).choose_spec.2 v (hg v).symm).symm
  have hm (v : V) : f (g v) = -f v := checkerSign_adj (M.adj_sub (hg v))
  have hshift := Equiv.sum_comp hgg.toPerm f
  change (∑ v : V, f (g v)) = ∑ v : V, f v at hshift
  simp only [hm, Finset.sum_neg_distrib, hS] at hshift
  norm_num at hshift

theorem every_hole_base_count (k : ℕ) (h : Fin (2*k+1) × Fin (2*k+1)) :
    (2 : ℕ)^k ∣ gridMatchingCount h := by
  by_cases hh : White h
  · simp [white_hole_count_zero k h hh]
  · exact black_hole_base_count k h hh

end OddGrid

namespace OddGrid

open Finset

theorem sum_fin_symmetric {R : Type*} [AddCommMonoid R] (k : ℕ)
    (f : Fin (2*k+1) → R) (hf : ∀ i, f i.rev = f i) :
    (∑ i, f i) = f ⟨k,by omega⟩ + (2 : ℕ) • ∑ u : Fin k, f ⟨k+1+u.val,by have := u.isLt; omega⟩ := by
  classical
  let c : Fin (2*k+1) := ⟨k,by omega⟩
  let right : Fin k ↪ Fin (2*k+1) :=
    ⟨fun u => ⟨k+1+u.val,by have := u.isLt; omega⟩, fun u v h => by
      have he := congrArg (Fin.val : Fin (2*k+1) → ℕ) h
      apply Fin.ext
      change k+1+u.val = k+1+v.val at he
      omega⟩
  let high := (Finset.univ : Finset (Fin k)).map right
  have hm (i : Fin (2*k+1)) : i ∈ high ↔ k < i.val := by
    simp only [high, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u,rfl⟩
      change k < k+1+u.val
      omega
    · intro hi
      refine ⟨⟨i.val-k-1,by have := i.isLt; omega⟩, Fin.ext ?_⟩
      change k+1+(i.val-k-1)=i.val
      omega
  let low := high.map Fin.revPerm.toEmbedding
  have hl (i : Fin (2*k+1)) : i ∈ low ↔ i.val < k := by
    simp only [low, Finset.mem_map, Equiv.toEmbedding_apply, Fin.revPerm_apply]
    constructor
    · rintro ⟨j,hj,rfl⟩
      have hh := (hm j).mp hj
      have := j.isLt
      rw [Fin.val_rev]
      omega
    · intro hi
      refine ⟨i.rev, (hm i.rev).mpr ?_, Fin.rev_rev i⟩
      rw [Fin.val_rev]
      have := i.isLt
      omega
  have hdis : Disjoint low high := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have := (hm i).mp hj
    have := (hl i).mp hi
    omega
  have hs : c ∉ low ∪ high := by
    simp only [Finset.mem_union, hl, hm, c]
    omega
  have huniv : (Finset.univ : Finset (Fin (2*k+1))) = insert c (low ∪ high) := by
    ext i
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_union, hl, hm]
    rcases lt_trichotomy i.val k with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inr h)
  rw [huniv, Finset.sum_insert hs, Finset.sum_union hdis]
  have hlow : (∑ i ∈ low, f i) = ∑ i ∈ high, f i := by
    simp [low, hf]
  have hhigh : (∑ i ∈ high, f i) = ∑ u : Fin k, f ⟨k+1+u.val,by have := u.isLt; omega⟩ := by
    simp [high, right]
    rfl
  rw [hlow,hhigh,two_nsmul]

theorem sum_symm_square {I R : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid R]
    (f : I → I → R) (hf : ∀ i j, f j i = f i j) :
    (∑ i : I, ∑ j : I, f i j) =
      (∑ i : I, f i i) + (2 : ℕ) • ∑ i : I, ∑ j : I, if i < j then f i j else 0 := by
  classical
  have hs : (∑ i : I, ∑ j : I, if j < i then f i j else 0) =
      ∑ i : I, ∑ j : I, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    simp_rw [hf]
  calc
    _ = ∑ i : I, ∑ j : I, ((if j = i then f i j else 0) +
        (if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne', hij.not_gt]
      · simp
      · simp [hji, hji.ne, hji.not_gt]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hs, two_nsmul, add_assoc]

theorem modulo_eight_from_counts {I : Type*} [Fintype I] [LinearOrder I] (k c : ℕ)
    (a d : I → ℕ) (g : I → I → ℕ)
    (hc : c % 2 = 1)
    (ha : ∀ i, 2^(k+1) ∣ a i)
    (hd : ∀ i, 2^(k+1) ∣ d i)
    (hg : ∀ i j, 2^k ∣ g i j) :
    ∃ m : ℕ,
      2^k * c^2 + 4 * ∑ i, a i + 4 * ∑ i, d i +
        8 * ∑ i, ∑ j, (if i < j then g i j else 0) = 2^k * m ∧ m % 8 = 1 := by
  classical
  have ha' : 2^(k+1) ∣ ∑ i, a i := Finset.dvd_sum fun i _ => ha i
  have hd' : 2^(k+1) ∣ ∑ i, d i := Finset.dvd_sum fun i _ => hd i
  have hg' : 2^k ∣ ∑ i, ∑ j, (if i < j then g i j else 0) := by
    apply Finset.dvd_sum
    intro i _
    apply Finset.dvd_sum
    intro j _
    by_cases h : i < j <;> simp [h, hg]
  obtain ⟨x,hx⟩ := ha'
  obtain ⟨y,hy⟩ := hd'
  obtain ⟨z,hz⟩ := hg'
  refine ⟨c^2 + 8*(x+y+z), ?_, ?_⟩
  · rw [hx,hy,hz,pow_succ]
    ring
  · have hr : c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by omega
    rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.pow_mod]
    rcases hr with h | h | h | h <;> rw [h]

end OddGrid

namespace OddGrid

open Finset

def gridCenter (k : ℕ) : Fin (2*k+1) := ⟨k, by omega⟩
def gridEast (k : ℕ) (u : Fin k) : Fin (2*k+1) := ⟨k+1+u.val, by have := u.isLt; omega⟩

theorem matching_count_swap {n : ℕ} (i j : Fin n) :
    gridMatchingCount (j,i) = gridMatchingCount (i,j) :=
  (gridMatchingCount_move (squareGridSwap n) (i,j)).symm

theorem matching_count_rev_second {n : ℕ} (i j : Fin n) :
    gridMatchingCount (i,j.rev) = gridMatchingCount (i,j) :=
  (gridMatchingCount_move (squareGridMirror n) (i,j)).symm

theorem matching_count_rev_first {n : ℕ} (i j : Fin n) :
    gridMatchingCount (i.rev,j) = gridMatchingCount (i,j) := by
  rw [matching_count_swap j i.rev, matching_count_rev_second, matching_count_swap i j]

theorem odd_square_count_orbits (k : ℕ) :
    let c := gridCenter k
    let q := gridEast k
    let f := fun i j : Fin (2*k+1) => gridMatchingCount (i,j)
    (∑ h : Fin (2*k+1) × Fin (2*k+1), gridMatchingCount h) =
      f c c + 4*(∑ i : Fin k, f c (q i)) + 4*(∑ i : Fin k, f (q i) (q i)) +
        8*(∑ i : Fin k, ∑ j : Fin k, if i < j then f (q i) (q j) else 0) := by
  dsimp only
  let c := gridCenter k
  let q := gridEast k
  let f := fun i j : Fin (2*k+1) => gridMatchingCount (i,j)
  rw [Fintype.sum_prod_type]
  change (∑ i, ∑ j, f i j) = _
  have hcol (i : Fin (2*k+1)) : (∑ j, f i j) = f i c + 2 * ∑ j : Fin k, f i (q j) := by
    simpa only [Nat.nsmul_eq_mul, c, q, gridCenter, gridEast] using sum_fin_symmetric k (f i) (matching_count_rev_second i)
  have hrow : (∑ i : Fin (2*k+1), ∑ j : Fin (2*k+1), f i j) =
      (∑ j, f c j) + 2 * ∑ i : Fin k, ∑ j, f (q i) j := by
    apply (sum_fin_symmetric k (fun i => ∑ j, f i j) ?_).trans
    · rfl
    · intro i
      apply Finset.sum_congr rfl
      exact fun j _ => matching_count_rev_first i j
  rw [hrow, hcol c]
  simp_rw [hcol]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hh : (∑ i : Fin k, f (q i) c) = ∑ i : Fin k, f c (q i) := by
    apply Finset.sum_congr rfl
    exact fun i _ => matching_count_swap c (q i)
  rw [hh, sum_symm_square (fun i j : Fin k => f (q i) (q j))
    (fun i j => matching_count_swap (q i) (q j))]
  simp only [Nat.nsmul_eq_mul]
  ring

theorem axial_east_count_always (k : ℕ) (i : Fin k) :
    2^(k+1) ∣ gridMatchingCount (gridCenter k, gridEast k i) := by
  by_cases h : White (gridCenter k, gridEast k i)
  · simp [white_hole_count_zero k _ h]
  · exact axial_count_of_sign axial_uniform_sign_holds k _
      (Or.inl rfl) (fun he => by
        have hc := he.2
        change k+1+i.val=k at hc
        omega) (by simpa [White] using h)

theorem total_count_given_center_diagonal (k : ℕ) (c : ℕ) (hc : c % 2 = 1)
    (hcenter : gridMatchingCount (gridCenter k, gridCenter k) = 2^k * c^2)
    (hdiag : ∀ i : Fin k, 2^(k+1) ∣ gridMatchingCount (gridEast k i, gridEast k i)) :
    ∃ m : ℕ, (∑ h : Fin (2*k+1) × Fin (2*k+1), gridMatchingCount h) = 2^k * m ∧ m % 8 = 1 := by
  rw [odd_square_count_orbits]
  dsimp only
  rw [hcenter]
  exact modulo_eight_from_counts k c
    (fun i => gridMatchingCount (gridCenter k, gridEast k i))
    (fun i => gridMatchingCount (gridEast k i, gridEast k i))
    (fun i j => gridMatchingCount (gridEast k i, gridEast k j))
    hc (axial_east_count_always k) hdiag
    (fun i j => every_hole_base_count k (gridEast k i, gridEast k j))

end OddGrid

namespace OddGrid

open Matrix Finset

def reflectCol {n : ℕ} : (Fin n × Fin n) ≃ (Fin n × Fin n) :=
  (Equiv.refl _).prodCongr Fin.revPerm

theorem reflectCol_apply {n : ℕ} (a : Fin n × Fin n) : reflectCol a = (a.1,a.2.rev) := rfl

theorem reflectCol_self {n : ℕ} (a : Fin n × Fin n) :
    reflectCol (reflectCol a) = a := by simp [reflectCol_apply]

theorem reflectCol_white (k : ℕ) (a : Fin (2*k+1) × Fin (2*k+1)) :
    White (reflectCol a) ↔ White a := odd_mirror_white k a

def reflectWhite (k : ℕ) : WhiteCells (2*k+1) ≃ WhiteCells (2*k+1) where
  toFun a := ⟨reflectCol a.val,(reflectCol_white k a.val).mpr a.property⟩
  invFun a := ⟨reflectCol a.val,(reflectCol_white k a.val).mpr a.property⟩
  left_inv a := Subtype.ext (reflectCol_self a.val)
  right_inv a := Subtype.ext (reflectCol_self a.val)

theorem reflected_sign (k : ℕ) (i : Fin (2*k+1)) : verticalSign i.rev = verticalSign i := by
  unfold verticalSign
  have he : i.rev.val % 2 = i.val % 2 := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [he]

theorem pathMatrix_reflected {n : ℕ} (a b : Fin n) :
    pathMatrix ℤ n a.rev b.rev = pathMatrix ℤ n a b := by
  have h := pathGraph_reverse a b
  simp only [SimpleGraph.pathGraph_adj] at h
  simp only [pathMatrix, h]

theorem signedGrid_reflected (k : ℕ) (a b : Fin (2*k+1) × Fin (2*k+1)) :
    signedGrid ℤ (2*k+1) verticalSign (reflectCol a) (reflectCol b) =
      signedGrid ℤ (2*k+1) verticalSign a b := by
  simp only [reflectCol_apply, signedGrid, Fin.rev_inj, reflected_sign, pathMatrix_reflected]

theorem gridMatrix_reflected {n : ℕ} (a b : Fin n × Fin n) :
    gridMatrix ℤ n (reflectCol a) (reflectCol b) = gridMatrix ℤ n a b := by
  simp only [reflectCol_apply, gridMatrix, Fin.rev_inj, pathMatrix_reflected]

theorem signed_restriction_four (k : ℕ) (hk : 0<k)
    (a : Fin (2*k+1) × Fin (2*k+1)) :
    let n := 2*k+1
    let w := fun b : Fin n × Fin n => pathMatrix ℤ n b.1 b.2 - 2 * correctionInt n b.1 b.2
    (4 : ℤ) ∣ ∑ b : WhiteCells n, signedGrid ℤ n verticalSign a b.val * w b.val := by
  dsimp only
  let n := 2*k+1
  let w := fun b : Fin n × Fin n => pathMatrix ℤ n b.1 b.2 - 2 * correctionInt n b.1 b.2
  let f := fun b : Fin n × Fin n => signedGrid ℤ n verticalSign a b * w b
  change (4 : ℤ) ∣ ∑ b : WhiteCells n, f b.val
  have hfull : (∑ b : WhiteCells n, f b.val) = ∑ b : Fin n × Fin n, f b := by
    classical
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
        have hn : ¬(b.1.val+1=b.2.val ∨ b.2.val+1=b.1.val) := by omega
        simp [f, w, pathMatrix, hn, correctionInt_zero_off_band _ _ hn]
  rw [hfull]
  exact signed_grid_first_channel_even_lift k hk a

theorem diagonal_repaired_lift (k c : ℕ) (hk : 0<k) (hc : k<c)
    (a : Fin (2*k+1) × Fin (2*k+1)) :
    let n := 2*k+1
    let w := fun b : Fin n × Fin n => pathMatrix ℤ n b.1 b.2 - 2 * correctionInt n b.1 b.2
    (4 : ℤ) ∣ ∑ b : WhiteCells n, repairedGrid c c a b.val * w (reflectCol b.val) := by
  dsimp only
  let n := 2*k+1
  let w := fun b : Fin n × Fin n => pathMatrix ℤ n b.1 b.2 - 2 * correctionInt n b.1 b.2
  change (4 : ℤ) ∣ ∑ b : WhiteCells n, repairedGrid c c a b.val * w (reflectCol b.val)
  have hf : (∑ b : WhiteCells n, repairedGrid c c a b.val * w (reflectCol b.val)) =
      ∑ b : WhiteCells n, signedGrid ℤ n verticalSign a b.val * w (reflectCol b.val) := by
    apply Finset.sum_congr rfl
    intro b _
    by_cases hr : axialRay c c a b.val
    · obtain ⟨hr₁, hr₂, hr₃⟩ := hr
      have hcol : b.val.2.val = a.2.val := congrArg Fin.val hr₁.symm
      have hs : 2*k+2 ≤ b.val.1.val + b.val.2.val := by rcases hr₃ with h | h <;> omega
      have hn : ¬(b.val.1.val+1=b.val.2.rev.val ∨ b.val.2.rev.val+1=b.val.1.val) := by
        rw [Fin.val_rev]
        have := b.val.2.isLt
        omega
      have hz : w (reflectCol b.val) = 0 := by
        change pathMatrix ℤ n b.val.1 b.val.2.rev - 2 * correctionInt n b.val.1 b.val.2.rev = 0
        simp only [pathMatrix, ite_eq_right hn, correctionInt_zero_off_band _ _ hn, mul_zero, sub_zero]
      rw [hz, mul_zero, mul_zero]
    · rw [repairedGrid, ite_eq_right hr]
  rw [hf]
  have hEq : (∑ b : WhiteCells n, signedGrid ℤ n verticalSign a b.val * w (reflectCol b.val)) =
      ∑ b : WhiteCells n, signedGrid ℤ n verticalSign (reflectCol a) b.val * w b.val := by
    calc
      _ = ∑ b : WhiteCells n, signedGrid ℤ n verticalSign
          (reflectCol a) (reflectWhite k b).val * w (reflectWhite k b).val := by
        apply Finset.sum_congr rfl
        intro b _
        change signedGrid ℤ n verticalSign a b.val * w (reflectCol b.val) =
          signedGrid ℤ n verticalSign (reflectCol a) (reflectCol b.val) * w (reflectCol b.val)
        rw [signedGrid_reflected]
      _ = _ := Equiv.sum_comp (reflectWhite k)
        (fun b : WhiteCells n => signedGrid ℤ n verticalSign (reflectCol a) b.val * w b.val)
  rw [hEq]
  exact signed_restriction_four k hk (reflectCol a)

end OddGrid

namespace OddGrid

open Matrix Finset

theorem diagonal_repaired_det (k c : ℕ) (hk : 0<k) (hc : k<c)
    (coord : WhiteCells (2*k+1) → Fin (2*k+1) × Fin (2*k+1)) :
    (2 : ℤ)^(k+1) ∣ (Matrix.of (fun i b : WhiteCells (2*k+1) =>
      repairedGrid c c (coord i) b.val)).det := by
  let n := 2*k+1
  let W := WhiteCells n
  let M : Matrix W W ℤ := fun i b => repairedGrid c c (coord i) b.val
  let A : Matrix W W ℤ := M.submatrix id (reflectWhite k)
  have hA (i b : W) : (2 : ℤ) ∣ A i b - gridMatrix ℤ n (reflectCol (coord i)) b.val := by
    have h := repaired_grid_modTwo c c (coord i) (reflectCol b.val)
    have hh := gridMatrix_reflected (coord i) (reflectCol b.val)
    rw [reflectCol_self] at hh
    rw [← hh] at h
    exact h
  let a₀ : Fin k := ⟨0, hk⟩
  obtain ⟨B, hb, hcol⟩ := exists_pivot_change (whitePivot k) (whiteChannelVector k)
    (whiteChannelVector_pivot k)
  let coeff : W → ℤ := Pi.single (whitePivot k a₀) 1
  let corr : W → ℤ := fun b => correctionInt n b.val.1 b.val.2
  have hcoeff : Odd (coeff (whitePivot k a₀)) := by simp [coeff]
  have he (a : Fin k) (i : W) : (2 : ℤ) ∣ (A * B) i (whitePivot k a) := by
    have hh := signed_grid_two_dvd_mulVec A (fun i => reflectCol (coord i)) hA
      (j := 2*a.val+1) (by omega) i
    change (2 : ℤ) ∣ (A *ᵥ whiteChannelVector k a) i at hh
    rw [← hcol a] at hh
    exact hh
  have hl (i : W) : (4 : ℤ) ∣ (A *ᵥ (B *ᵥ coeff - (2 : ℤ) • corr)) i := by
    have hh := diagonal_repaired_lift k c hk hc (coord i)
    dsimp only at hh
    have hv : B *ᵥ coeff = fun b : W => pathMatrix ℤ n b.val.1 b.val.2 := by
      change B *ᵥ (Pi.single (whitePivot k a₀) 1) = _
      rw [Matrix.mulVec_single_one, hcol a₀]
      rfl
    rw [hv]
    let w : W → ℤ := fun b => pathMatrix ℤ n b.val.1 b.val.2 - 2 * correctionInt n b.val.1 b.val.2
    change (4 : ℤ) ∣ ∑ b : W, A i b * w b
    have hsum : (∑ b : W, A i b * w b) = ∑ b : W, M i b * w (reflectWhite k b) := by
      have hf (b : W) : reflectWhite k (reflectWhite k b) = b :=
        (reflectWhite k).left_inv b
      calc
        _ = ∑ b : W, A i (reflectWhite k b) * w (reflectWhite k b) :=
          (Equiv.sum_comp (reflectWhite k) (fun b : W => A i b * w b)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b _
          change M i (reflectWhite k (reflectWhite k b)) * w (reflectWhite k b) = _
          rw [hf]
    rw [hsum]
    exact hh
  have h := pow_two_succ_dvd_det_of_lifted_column A B hb (whitePivot k) a₀ coeff corr hcoeff he hl
  rw [Fintype.card_fin] at h
  have hdet : A.det = (Equiv.Perm.sign (reflectWhite k) : ℤ) * M.det := by
    exact Matrix.det_permute' (reflectWhite k) M
  rw [hdet] at h
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul, Int.units_natAbs, one_mul] at hd
  change (2 : ℤ)^(k+1) ∣ M.det
  exact Int.natAbs_dvd_natAbs.mp hd

theorem diagonal_hole_extra_count (k : ℕ) (i : Fin k) :
    2^(k+1) ∣ gridMatchingCount (gridEast k i, gridEast k i) := by
  classical
  let h := (gridEast k i, gridEast k i)
  have hh : ¬White h := by simp [h, White]
  let r := @puncturedRelation (2*k+1) h
  have hcard : gridMatchingCount h = Nat.card {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
    Nat.card_congr (perfectMatchingIso (puncturedGridIso h hh))
  change 2^(k+1) ∣ gridMatchingCount h
  rw [hcard]
  by_cases he : Nonempty {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching}
  · obtain ⟨M⟩ := he
    let e := (bijectionOfMatching M).val
    let A := anyRepairedMatrix e
    obtain ⟨s, hs, hp⟩ := any_uniform_sign hh e
    have hz (a b : WhiteCells (2*k+1)) (hn : ¬r (e a) b) : A a b = 0 :=
      repairedGrid_zero _ _ hn
    rw [← natAbs_det_eq_matching_count r e A s hs hz hp]
    have hk : 0 < k := by have := i.isLt; omega
    have hc : k < (gridEast k i).val := by dsimp [gridEast]; omega
    have hd : (2 : ℤ)^(k+1) ∣ A.det :=
      diagonal_repaired_det k (gridEast k i).val hk hc (fun j => (e j).val)
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow] at hd'
    exact hd'
  · have : IsEmpty {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
      not_nonempty_iff.mp he
    simp

theorem total_count_given_center (k c : ℕ) (hc : c % 2 = 1)
    (hcenter : gridMatchingCount (gridCenter k, gridCenter k) = 2^k * c^2) :
    ∃ m : ℕ, (∑ h : Fin (2*k+1) × Fin (2*k+1), gridMatchingCount h) = 2^k * m ∧ m % 8 = 1 :=
  total_count_given_center_diagonal k c hc hcenter (diagonal_hole_extra_count k)

end OddGrid
