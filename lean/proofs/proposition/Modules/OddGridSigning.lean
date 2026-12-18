import OddGridCrossings

namespace OddGrid

open Finset PositionedDomino

variable {n : ℕ}

def PositionedDomino.startCell (e : PositionedDomino n) : Fin n × Fin n :=
  (⟨e.row,e.row_lt⟩, ⟨e.col,e.col_lt⟩)

def PositionedDomino.endCell (e : PositionedDomino n) : Fin n × Fin n :=
  (⟨e.endRow,e.row_bound⟩, ⟨e.endCol,e.col_bound⟩)

def cellIndex (a : Fin n × Fin n) := rowIndex n a.1.val a.2.val

theorem cellIndex_injective : Function.Injective (@cellIndex n) := by
  intro a b h
  obtain ⟨h₁,h₂⟩ := rowIndex_injective a.2.isLt b.2.isLt h
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

theorem exists_positionedDomino {a b : Fin n × Fin n} (h : (squareGrid n).Adj a b) :
    ∃ e : PositionedDomino n,
      (e.startCell = a ∧ e.endCell = b) ∨ (e.startCell = b ∧ e.endCell = a) := by
  have hv {a b : Fin n × Fin n} (hr : a.1.val + 1 = b.1.val) (hc : a.2 = b.2) :
      ∃ e : PositionedDomino n, e.startCell = a ∧ e.endCell = b := by
    let e : PositionedDomino n :=
      ⟨a.1.val,a.2.val,true,by simp [hr], by simp⟩
    refine ⟨e, Prod.ext (Fin.ext rfl) (Fin.ext rfl), Prod.ext (Fin.ext hr) hc⟩
  have hh {a b : Fin n × Fin n} (hr : a.1 = b.1) (hc : a.2.val + 1 = b.2.val) :
      ∃ e : PositionedDomino n, e.startCell = a ∧ e.endCell = b := by
    let e : PositionedDomino n :=
      ⟨a.1.val,a.2.val,false,by simp, by simp [hc]⟩
    refine ⟨e, Prod.ext (Fin.ext rfl) (Fin.ext rfl), Prod.ext hr (Fin.ext hc)⟩
  simp only [squareGrid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at h
  rcases h with ⟨hrs,hc⟩ | ⟨hcs,hr⟩
  · rcases hrs with hs | hs
    · obtain ⟨e, he⟩ := hv hs hc
      exact ⟨e, Or.inl he⟩
    · obtain ⟨e, he⟩ := hv hs hc.symm
      exact ⟨e, Or.inr he⟩
  · rcases hcs with hs | hs
    · obtain ⟨e, he⟩ := hh hr hs
      exact ⟨e, Or.inl he⟩
    · obtain ⟨e, he⟩ := hh hr.symm hs
      exact ⟨e, Or.inr he⟩

noncomputable def matchingDomino {h : Fin n × Fin n}
    (e : WhiteCells n ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w)
    (w : WhiteCells n) : PositionedDomino n :=
  (exists_positionedDomino (he w)).choose

theorem matchingDomino_endpoints {h : Fin n × Fin n}
    (e : WhiteCells n ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w)
    (w : WhiteCells n) :
    let d := matchingDomino e he w
    (d.startCell = (e w).val ∧ d.endCell = w.val) ∨ (d.startCell = w.val ∧ d.endCell = (e w).val) :=
  (exists_positionedDomino (he w)).choose_spec

theorem matchingDomino_disjoint {h : Fin n × Fin n}
    (e : WhiteCells n ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w)
    {v w : WhiteCells n} (hvw : v ≠ w) :
    ∀ a ∈ ({(matchingDomino e he v).startCell,(matchingDomino e he v).endCell} :
      Set (Fin n × Fin n)), ∀ b ∈ ({(matchingDomino e he w).startCell,(matchingDomino e he w).endCell} :
      Set (Fin n × Fin n)), a ≠ b := by
  have hvw₀ : v.val ≠ w.val := fun h => hvw (Subtype.ext h)
  have hvw₁ : (e v).val ≠ (e w).val := fun h => hvw (e.injective (Subtype.ext h))
  have hb₁ : (e v).val ≠ w.val := fun h => (e v).property.1 (h ▸ w.property)
  have hb₂ : v.val ≠ (e w).val := fun h => (e w).property.1 (h ▸ v.property)
  intro a ha b hb
  rcases matchingDomino_endpoints e he v with hv | hv <;>
    rcases matchingDomino_endpoints e he w with hw | hw <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hv.1, hv.2, hw.1, hw.2] at ha hb <;>
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> assumption

theorem sum_matchingDomino {R : Type*} [AddCommMonoid R] {h : Fin n × Fin n} (hh : ¬White h)
    (e : WhiteCells n ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w)
    (F : Fin n × Fin n → R) :
    (∑ w : WhiteCells n, (F (matchingDomino e he w).startCell + F (matchingDomino e he w).endCell)) =
      ∑ b : {b : Fin n × Fin n // b ≠ h}, F b.val := by
  have hterm (w : WhiteCells n) :
      F (matchingDomino e he w).startCell + F (matchingDomino e he w).endCell =
        F (e w).val + F w.val := by
    rcases matchingDomino_endpoints e he w with hw | hw
    · rw [hw.1, hw.2]
    · rw [hw.1, hw.2, add_comm]
  calc
    _ = ∑ w : WhiteCells n, (F (e w).val + F w.val) := Finset.sum_congr rfl (fun w _ => hterm w)
    _ = (∑ b : BlackPunctured h, F b.val) + ∑ w : WhiteCells n, F w.val := by
      rw [Finset.sum_add_distrib]
      exact congrArg (fun x => x + ∑ w : WhiteCells n, F w.val)
        (Equiv.sum_comp e (fun b : BlackPunctured h => F b.val))
    _ = _ := by
      rw [← Equiv.sum_comp (colorsEquiv h hh).symm (fun b : {b : Fin n × Fin n // b ≠ h} => F b.val),
        Fintype.sum_sum_type]
      rfl

end OddGrid

namespace OddGrid

open Finset PositionedDomino

variable {n : ℕ} {h : Fin n × Fin n}

def repairExponent (h : Fin n × Fin n) (d : PositionedDomino n) : ℕ :=
  if d.vertical then d.col + inRowPrefix d.endRow d.col h.1.val h.2.val else 0

theorem matching_oriented_sum (hh : ¬White h)
    (e : WhiteCells n ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w)
    (i : WhiteCells n) :
    (∑ j : WhiteCells n, orientedCrossBit (matchingDomino e he i) (matchingDomino e he j)) =
      (repairExponent h (matchingDomino e he i) : ZMod 2) := by
  classical
  let d := matchingDomino e he i
  by_cases hv : d.vertical = true
  · let r : Fin n := ⟨d.endRow,d.row_bound⟩
    let F := fun b : Fin n × Fin n => (inRowPrefix r.val d.col b.1.val b.2.val : ZMod 2)
    have heq (j : WhiteCells n) :
        orientedCrossBit d (matchingDomino e he j) =
          F (matchingDomino e he j).startCell + F (matchingDomino e he j).endCell := by
      unfold orientedCrossBit
      apply vertical_prefix_parity _ _ hv
      by_cases hij : i = j
      · exact Or.inl (congrArg (matchingDomino e he) hij)
      · right
        have hd := matchingDomino_disjoint e he hij d.endCell (by simp [d])
        refine ⟨?_, ?_⟩
        · intro hEq
          apply hd (matchingDomino e he j).startCell (by simp)
          apply cellIndex_injective
          exact hEq
        · intro hEq
          apply hd (matchingDomino e he j).endCell (by simp)
          apply cellIndex_injective
          exact hEq
    calc
      _ = ∑ j : WhiteCells n, (F (matchingDomino e he j).startCell + F (matchingDomino e he j).endCell) :=
        Finset.sum_congr rfl (fun j _ => heq j)
      _ = ∑ b : {b : Fin n × Fin n // b ≠ h}, F b.val := sum_matchingDomino hh e he F
      _ = _ := by
        have hs := sum_punctured_prefix h r d.col d.col_lt.le
        simpa [F, d, repairExponent, hv] using hs
  · have hno (j : WhiteCells n) : ¬ d.crossesInto (matchingDomino e he j) := fun h => hv h.1
    have h0 : repairExponent h d = 0 := by simp [repairExponent, hv]
    change (∑ j : WhiteCells n, orientedCrossBit d (matchingDomino e he j)) = (repairExponent h d : ZMod 2)
    simp [orientedCrossBit, hno, h0]

theorem matching_crossings (hh : ¬White h) [ordering : LinearOrder (WhiteCells n)]
    (e : WhiteCells n ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w) :
    let d := matchingDomino e he
    (∑ i : WhiteCells n, ∑ j : WhiteCells n,
      if @LT.lt _ ordering.toLT i j ∧ chordCross (d i).start (d i).finish (d j).start (d j).finish then (1 : ZMod 2) else 0) =
      ∑ i : WhiteCells n, (repairExponent h (d i) : ZMod 2) := by
  dsimp only
  apply (grid_crossing_sum (matchingDomino e he) ?_).trans
  · apply Finset.sum_congr rfl
    exact fun i _ => matching_oriented_sum hh e he i
  · intro i j hIndex
    by_contra hn
    have hd := matchingDomino_disjoint e he hn (matchingDomino e he i).startCell (by simp)
      (matchingDomino e he j).startCell (by simp)
    apply hd
    apply cellIndex_injective
    exact hIndex

end OddGrid

namespace OddGrid

open Finset

/-- The parity of the sum of earlier row-major endpoint indices is fixed
by the retained vertices when every edge is horizontal or vertical. -/
theorem grid_earlier_color_parity (k : ℕ) {ι : Type*} [Fintype ι]
    (l r rowL rowR v : ι → ℕ) (l' r' rowL' rowR' v' : ι → ℕ)
    (hl : ∀ i, r i = l i + 1 + 2 * k * v i)
    (hl' : ∀ i, r' i = l' i + 1 + 2 * k * v' i)
    (hr : ∀ i, rowR i = rowL i + v i)
    (hr' : ∀ i, rowR' i = rowL' i + v' i)
    (hidx : ∑ i, (l i + r i) = ∑ i, (l' i + r' i))
    (hrow : ∑ i, (rowL i + rowR i) = ∑ i, (rowL' i + rowR' i)) :
    (∑ i, l i) % 2 = (∑ i, l' i) % 2 := by
  simp only [hl, hl', Finset.sum_add_distrib, ← Finset.mul_sum] at hidx
  simp only [hr, hr', Finset.sum_add_distrib] at hrow
  have hV : (∑ i, v i) % 2 = (∑ i, v' i) % 2 := by omega
  have h : (∑ i, l i) + k * (∑ i, v i) = (∑ i, l' i) + k * (∑ i, v' i) := by
    simp only [mul_assoc] at hidx
    omega
  have hm : (k * (∑ i, v i)) % 2 = (k * (∑ i, v' i)) % 2 := by
    rw [Nat.mul_mod k (∑ i, v i), Nat.mul_mod k (∑ i, v' i), hV]
  omega

end OddGrid

namespace OddGrid

open Finset PositionedDomino

theorem verticalSign_pow {n : ℕ} (j : Fin n) : verticalSign j = (-1 : ℤ)^j.val := by
  rw [neg_one_pow_eq_pow_mod_two]
  unfold verticalSign
  by_cases h : j.val%2 = 0
  · simp [h]
  · have h₁ : j.val%2 = 1 := by omega
    simp [h₁]

theorem repaired_domino_weight {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (hr : h.1.val = k) (d : PositionedDomino (2*k+1)) :
    repairedGrid k h.2.val d.startCell d.endCell = (-1 : ℤ)^repairExponent h d := by
  let i : Fin (2*k+1) := ⟨d.row,d.row_lt⟩
  let j : Fin (2*k+1) := ⟨d.col,d.col_lt⟩
  by_cases hv : d.vertical = true
  · have hib : i.val+1 < 2*k+1 := by simpa [i,hv] using d.row_bound
    have hi : d.endCell = ((⟨i.val+1,hib⟩ : Fin (2*k+1)),j) := by
      exact Prod.ext (Fin.ext (by simp [i,PositionedDomino.endCell,endRow,hv])) (Fin.ext (by simp [j,PositionedDomino.endCell,endCol,hv]))
    rw [hi, show d.startCell = (i,j) from rfl, repairedGrid_vertical i j hib, verticalSign_pow]
    have hcond : (i.val+1=k ∧ h.2.val<j.val) ↔
        h.1.val=d.endRow ∧ h.2.val<d.col := by
      simp [hr, i, j, endRow, hv, eq_comm]
    simp only [repairExponent, hv, ite_true, inRowPrefix, pow_add, hcond]
    by_cases hq : h.1.val=d.endRow ∧ h.2.val<d.col <;> simp [hq, j]
  · have hv' : d.vertical = false := Bool.eq_false_iff.mpr hv
    have hjb : j.val+1 < 2*k+1 := by simpa [j,hv'] using d.col_bound
    have hj : d.endCell = (i,(⟨j.val+1,hjb⟩ : Fin (2*k+1))) := by
      exact Prod.ext (Fin.ext (by simp [i,PositionedDomino.endCell,endRow,hv'])) (Fin.ext (by simp [j,PositionedDomino.endCell,endCol,hv']))
    rw [hj, show d.startCell = (i,j) from rfl, repairedGrid_horizontal i j hjb]
    simp [repairExponent, hv']

theorem matching_weight_exponent {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (hr : h.1.val = k) (e : WhiteCells (2*k+1) ≃ BlackPunctured h)
    (he : ∀ w, puncturedRelation (e w) w) :
    (∏ w : WhiteCells (2*k+1), repairedGrid k h.2.val (e w).val w.val) =
      (-1 : ℤ)^(∑ w : WhiteCells (2*k+1), repairExponent h (matchingDomino e he w)) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro w _
  have hh := repaired_domino_weight hr (matchingDomino e he w)
  rcases matchingDomino_endpoints e he w with hw | hw
  · rwa [hw.1,hw.2] at hh
  · rwa [hw.1,hw.2,repairedGrid_symm k h.2.val w.val (e w).val] at hh

theorem cellIndex_mod_two {k : ℕ} (a : Fin (2*k+1) × Fin (2*k+1)) :
    cellIndex a % 2 = (a.1.val + a.2.val) % 2 := by
  unfold cellIndex rowIndex
  rw [Nat.add_mod (a.1.val*(2*k+1)) a.2.val 2, Nat.mul_mod a.1.val (2*k+1) 2,
    show (2*k+1)%2 = 1 by omega, mul_one, Nat.mod_mod]
  exact (Nat.add_mod a.1.val a.2.val 2).symm

theorem cellIndex_mod_two_black {k : ℕ} {a : Fin (2*k+1) × Fin (2*k+1)} (h : ¬White a) :
    cellIndex a % 2 = 0 := by
  rw [cellIndex_mod_two]
  simp only [White, not_not] at h
  omega

theorem cellIndex_mod_two_white {k : ℕ} {a : Fin (2*k+1) × Fin (2*k+1)} (h : White a) :
    cellIndex a % 2 = 1 := by
  rw [cellIndex_mod_two]
  unfold White at h
  omega

theorem domino_finish_index {k : ℕ} (d : PositionedDomino (2*k+1)) :
    d.finish = d.start + 1 + 2*k*(if d.vertical then 1 else 0) := by
  unfold finish start endCol endRow rowIndex
  cases h : d.vertical <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero, h] <;> ring

theorem matching_early_parity {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)} (hh : ¬White h)
    (e f : WhiteCells (2*k+1) ≃ BlackPunctured h)
    (he : ∀ w, puncturedRelation (e w) w) (hf : ∀ w, puncturedRelation (f w) w) :
    let a := matchingDomino e he
    let b := matchingDomino f hf
    (∑ w : WhiteCells (2*k+1), (a w).start) % 2 = (∑ w : WhiteCells (2*k+1), (b w).start) % 2 := by
  dsimp only
  refine grid_earlier_color_parity k
    (fun w => (matchingDomino e he w).start) (fun w => (matchingDomino e he w).finish)
    (fun w => (matchingDomino e he w).row) (fun w => (matchingDomino e he w).endRow)
    (fun w => if (matchingDomino e he w).vertical then 1 else 0)
    (fun w => (matchingDomino f hf w).start) (fun w => (matchingDomino f hf w).finish)
    (fun w => (matchingDomino f hf w).row) (fun w => (matchingDomino f hf w).endRow)
    (fun w => if (matchingDomino f hf w).vertical then 1 else 0)
    (fun w => domino_finish_index _) (fun w => domino_finish_index _)
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · exact (sum_matchingDomino hh e he cellIndex).trans (sum_matchingDomino hh f hf cellIndex).symm
  · exact (sum_matchingDomino hh e he (fun a => a.1.val)).trans
      (sum_matchingDomino hh f hf (fun a => a.1.val)).symm

theorem matching_internal_inversion {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h)
    (he : ∀ w, puncturedRelation (e w) w) (w : WhiteCells (2*k+1)) :
    invBit (cellIndex (e w).val) (cellIndex w.val) = (matchingDomino e he w).start % 2 := by
  let d := matchingDomino e he w
  have hlt : cellIndex d.startCell < cellIndex d.endCell := d.start_lt_finish
  rcases matchingDomino_endpoints e he w with hw | hw
  · have hn : ¬ cellIndex w.val < cellIndex (e w).val := by
      rw [hw.1,hw.2] at hlt
      exact hlt.not_gt
    change invBit (cellIndex (e w).val) (cellIndex w.val) = cellIndex d.startCell % 2
    rw [invBit, ite_eq_right hn, hw.1, cellIndex_mod_two_black (e w).property.1]
  · have hp : cellIndex w.val < cellIndex (e w).val := by
      rw [hw.1,hw.2] at hlt
      exact hlt
    change invBit (cellIndex (e w).val) (cellIndex w.val) = cellIndex d.startCell % 2
    rw [invBit, ite_eq_left hp, hw.1, cellIndex_mod_two_white w.property]

end OddGrid

namespace OddGrid

open Equiv Equiv.Perm Finset PositionedDomino

abbrev PuncturedCells {n : ℕ} (h : Fin n × Fin n) := {b : Fin n × Fin n // b ≠ h}

instance (priority := 2000) whiteCellOrder (n : ℕ) : LinearOrder (WhiteCells n) :=
  LinearOrder.lift' (fun a : WhiteCells n => cellIndex a.val)
    (fun _ _ h => Subtype.ext (cellIndex_injective h))

instance (priority := 2000) puncturedCellOrder {n : ℕ} (h : Fin n × Fin n) :
    LinearOrder (PuncturedCells h) :=
  LinearOrder.lift' (fun a : PuncturedCells h => cellIndex a.val)
    (fun _ _ h => Subtype.ext (cellIndex_injective h))

def matchingEnumeration {n : ℕ} {h : Fin n × Fin n} (hh : ¬White h)
    (e : WhiteCells n ≃ BlackPunctured h) :
    Lex (WhiteCells n × Bool) ≃ PuncturedCells h :=
  toLex.symm.trans (((Equiv.prodComm (WhiteCells n) Bool).trans
    (Equiv.boolProdEquivSum (WhiteCells n))).trans
    ((Equiv.sumCongr e (Equiv.refl (WhiteCells n))).trans (colorsEquiv h hh).symm))

theorem enumeration_false {n : ℕ} {h : Fin n × Fin n} (hh : ¬White h)
    (e : WhiteCells n ≃ BlackPunctured h) (w : WhiteCells n) :
    (matchingEnumeration hh e (toLex (w,false))).val = (e w).val := rfl

theorem enumeration_true {n : ℕ} {h : Fin n × Fin n} (hh : ¬White h)
    (e : WhiteCells n ≃ BlackPunctured h) (w : WhiteCells n) :
    (matchingEnumeration hh e (toLex (w,true))).val = w.val := rfl

theorem matching_signature_twist {n : ℕ} {h : Fin n × Fin n} (hh : ¬White h)
    (e : WhiteCells n ≃ BlackPunctured h) (p : Perm (WhiteCells n)) :
    orderedSignature (matchingEnumeration hh (p.trans e)) =
      sign p * orderedSignature (matchingEnumeration hh e) := by
  let q := (colorsEquiv h hh).symm.permCongr
    (Equiv.sumCongr (e.permCongr p) (1 : Perm (WhiteCells n)))
  have he : matchingEnumeration hh (p.trans e) = (matchingEnumeration hh e).trans q := by
    apply Equiv.ext
    intro x
    obtain ⟨⟨w,b⟩, rfl⟩ := (toLex : WhiteCells n × Bool ≃ Lex (WhiteCells n × Bool)).surjective x
    apply Subtype.ext
    cases b <;> simp [q, matchingEnumeration, Equiv.permCongr_apply]
  rw [he, orderedSignature_comp_perm]
  simp [q, sign_sumCongr, sign_permCongr]

theorem matching_signature_exponent {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)} (hh : ¬White h)
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h) (he : ∀ w, puncturedRelation (e w) w) :
    let d := matchingDomino e he
    ((orderedSignature (matchingEnumeration hh e) : ℤˣ) : ℤ) =
      (-1 : ℤ)^((∑ w, (d w).start) + (∑ w, repairExponent h (d w))) := by
  classical
  dsimp only
  let E := matchingEnumeration hh e
  let f := fun x => cellIndex (E x).val
  let d := matchingDomino e he
  have hInj : Function.Injective f := fun _ _ h => E.injective (Subtype.ext (cellIndex_injective h))
  have hcard : (inversionPairs E).card = (inversionPairs f).card := by rfl
  have hf₀ (w : WhiteCells (2*k+1)) : f (toLex (w,false)) = cellIndex (e w).val := rfl
  have hf₁ (w : WhiteCells (2*k+1)) : f (toLex (w,true)) = cellIndex w.val := rfl
  have hwithin :
      (∑ w : WhiteCells (2*k+1), (invBit (f (toLex (w,false))) (f (toLex (w,true))) : ZMod 2)) =
        ((∑ w : WhiteCells (2*k+1), (d w).start : ℕ) : ZMod 2) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [hf₀, hf₁, matching_internal_inversion e he w, ZMod.natCast_mod]
  have hcross (i j : WhiteCells (2*k+1)) :
      chordCross (f (toLex (i,false))) (f (toLex (i,true)))
        (f (toLex (j,false))) (f (toLex (j,true))) ↔
      chordCross (d i).start (d i).finish (d j).start (d j).finish := by
    change _ ↔ chordCross (cellIndex (d i).startCell) (cellIndex (d i).endCell)
      (cellIndex (d j).startCell) (cellIndex (d j).endCell)
    rw [hf₀,hf₁,hf₀,hf₁]
    rcases matchingDomino_endpoints e he i with hi | hi <;>
      rcases matchingDomino_endpoints e he j with hj | hj <;>
      simp only [d, hi.1,hi.2,hj.1,hj.2] <;>
      first | exact (chordCross_swap_right _ _ _ _).symm
            | exact (chordCross_swap_left _ _ _ _).symm
            | exact ((chordCross_swap_left _ _ _ _).trans (chordCross_swap_right _ _ _ _)).symm
  have hsum := sum_pair_signature f hInj
  simp only [hwithin, hcross] at hsum
  rw [matching_crossings hh e he] at hsum
  rw [← Nat.cast_sum, ← Nat.cast_add] at hsum
  have hm := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hsum
  change ((orderedSignature E : ℤˣ) : ℤ) = _
  simp only [orderedSignature, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hcard]
  exact (neg_one_pow_eq_pow_mod_two _).trans
    ((congrArg (fun m => (-1 : ℤ)^m) hm).trans (neg_one_pow_eq_pow_mod_two _).symm)

end OddGrid

namespace OddGrid

open Equiv Equiv.Perm Finset PositionedDomino

theorem int_unit_mul_self (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem signed_matching_term {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)} (hh : ¬White h)
    (hr : h.1.val = k) (e : WhiteCells (2*k+1) ≃ BlackPunctured h)
    (p : Perm (WhiteCells (2*k+1))) (hp : ∀ w, puncturedRelation (e (p w)) w) :
    let d := matchingDomino (p.trans e) hp
    let B := orderedSignature (matchingEnumeration hh e)
    (sign p : ℤ) * (∏ w, repairedMatrix e (p w) w) = (B : ℤ) * (-1 : ℤ)^(∑ w, (d w).start) := by
  dsimp only
  let A := ∑ w : WhiteCells (2*k+1), (matchingDomino (p.trans e) hp w).start
  let E := ∑ w : WhiteCells (2*k+1), repairExponent h (matchingDomino (p.trans e) hp w)
  let B := orderedSignature (matchingEnumeration hh e)
  have hW : (∏ w, repairedMatrix e (p w) w) = (-1 : ℤ)^E :=
    matching_weight_exponent hr (p.trans e) hp
  have h := matching_signature_exponent hh (p.trans e) hp
  dsimp only at h
  rw [matching_signature_twist] at h
  change ((sign p * B : ℤˣ) : ℤ) = (-1 : ℤ)^(A+E) at h
  rw [Units.val_mul, pow_add] at h
  have hs : (B : ℤ) * B = 1 := int_unit_mul_self B
  have he : (-1 : ℤ)^E * (-1 : ℤ)^E = 1 := by rw [← mul_pow]; simp
  change (sign p : ℤ) * (∏ w, repairedMatrix e (p w) w) = (B : ℤ) * (-1 : ℤ)^A
  rw [hW]
  calc
    _ = (B : ℤ) * (((sign p : ℤ) * B) * (-1 : ℤ)^E) := by
      calc
        _ = ((B : ℤ) * B) * ((sign p : ℤ) * (-1 : ℤ)^E) := by rw [hs, one_mul]
        _ = _ := by ring
    _ = _ := by rw [h]; rw [mul_assoc, he, mul_one]

theorem axial_uniform_sign_holds : axial_uniform_sign := by
  intro k h hr _ hh e
  classical
  by_cases hex : ∃ p : Perm (WhiteCells (2*k+1)), ∀ w, puncturedRelation (e (p w)) w
  · obtain ⟨p₀,h₀⟩ := hex
    let d₀ := matchingDomino (p₀.trans e) h₀
    let B := orderedSignature (matchingEnumeration hh e)
    let A := ∑ w : WhiteCells (2*k+1), (d₀ w).start
    refine ⟨(B : ℤ) * (-1 : ℤ)^A, ?_, ?_⟩
    · simp [Int.natAbs_mul, Int.natAbs_pow]
    · intro p hp
      have hterm := signed_matching_term hh hr e p hp
      dsimp only at hterm
      let d := matchingDomino (p.trans e) hp
      let C := ∑ w : WhiteCells (2*k+1), (d w).start
      have hpar : C % 2 = A % 2 := matching_early_parity hh (p.trans e) (p₀.trans e) hp h₀
      have he : (-1 : ℤ)^C = (-1 : ℤ)^A :=
        (neg_one_pow_eq_pow_mod_two C).trans
          ((congrArg (fun n => (-1 : ℤ)^n) hpar).trans (neg_one_pow_eq_pow_mod_two A).symm)
      change (sign p : ℤ) * (∏ w, repairedMatrix e (p w) w) = (B : ℤ) * (-1 : ℤ)^C at hterm
      rw [he] at hterm
      exact hterm
  · exact ⟨1, rfl, fun p hp => False.elim (hex ⟨p,hp⟩)⟩

end OddGrid
