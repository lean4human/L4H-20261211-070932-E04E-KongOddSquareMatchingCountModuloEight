import OddGridMatchings

namespace OddGrid

open Finset Equiv Equiv.Perm

theorem sign_fin_eq_signAux {n : ℕ} (p : Perm (Fin n)) : sign p = signAux p := by
  induction p using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul p i j hne ih =>
    simp [signAux_mul, signAux_swap hne, sign_swap hne, ih]

def inversionPairs {α β : Type*} [LinearOrder α] [LinearOrder β] [Fintype α]
    (f : α → β) : Finset (α × α) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ f p.2 < f p.1)

theorem sign_fin_eq_inversionPairs {n : ℕ} (f : Perm (Fin n)) :
    sign f = (-1 : ℤˣ) ^ (inversionPairs f).card := by
  classical
  rw [sign_fin_eq_signAux, signAux]
  have hf (a : Σ _ : Fin n, Fin n) (ha : a ∈ finPairsLT n) :
      (if f a.1 ≤ f a.2 then (-1 : ℤˣ) else 1) =
        if f a.1 < f a.2 then -1 else 1 := by
    have hn : f a.1 ≠ f a.2 := f.injective.ne (ne_of_gt (mem_finPairsLT.mp ha))
    simp [le_iff_lt_or_eq, hn]
  rw [Finset.prod_congr rfl hf, ← Finset.prod_filter, Finset.prod_const]
  congr 1
  apply Finset.card_bij (fun a _ => (a.2, a.1))
  · intro a ha
    simp only [mem_filter, mem_finPairsLT] at ha
    simp [inversionPairs, ha]
  · intro a ha b hb e
    cases a
    cases b
    simpa using And.symm (Prod.mk.inj e)
  · rintro ⟨i,j⟩ h
    have hh : i < j ∧ f j < f i := by simpa [inversionPairs] using h
    exact ⟨⟨j,i⟩, by simpa only [mem_filter, mem_finPairsLT] using hh, rfl⟩

noncomputable def orderedSignature {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype α] [Fintype β] (e : α ≃ β) : ℤˣ :=
  (-1 : ℤˣ) ^ (inversionPairs e).card

theorem orderedSignature_to_fin {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype α] [Fintype β] {n : ℕ} (a : Fin n ≃o α) (b : Fin n ≃o β) (e : α ≃ β) :
    orderedSignature e = sign ((a.toEquiv.trans e).trans b.toEquiv.symm) := by
  classical
  rw [orderedSignature, sign_fin_eq_inversionPairs]
  congr 1
  symm
  apply Finset.card_bij (fun p _ => (a p.1, a p.2))
  · intro p hp
    simpa [inversionPairs] using hp
  · intro p hp q hq he
    exact Prod.ext (a.injective (congrArg Prod.fst he)) (a.injective (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ h
    refine ⟨(a.symm x,a.symm y), ?_, by simp⟩
    simpa [inversionPairs] using h

theorem orderedSignature_comp_perm {α β : Type*} [LinearOrder α] [LinearOrder β]
    [Fintype α] [Fintype β] (e : α ≃ β) (p : Perm β) :
    orderedSignature (e.trans p) = sign p * orderedSignature e := by
  let a := Fintype.orderIsoFinOfCardEq α rfl
  let b := Fintype.orderIsoFinOfCardEq β (Fintype.card_congr e).symm
  rw [orderedSignature_to_fin a b, orderedSignature_to_fin a b]
  have he : ((a.toEquiv.trans (e.trans p)).trans b.toEquiv.symm) =
      (((a.toEquiv.trans e).trans b.toEquiv.symm).trans
        ((b.toEquiv.trans p).trans b.toEquiv.symm)) := by
    ext i
    simp
  rw [he, sign_trans, sign_trans_trans_symm]

end OddGrid

namespace OddGrid

def invBit {V : Type*} [LinearOrder V] (a b : V) : ℕ := if b < a then 1 else 0

def chordCross {V : Type*} [LinearOrder V] (a b x y : V) : Prop :=
  (min a b < min x y ∧ min x y < max a b ∧ max a b < max x y) ∨
    (min x y < min a b ∧ min a b < max x y ∧ max x y < max a b)

instance {V : Type*} [LinearOrder V] (a b x y : V) : Decidable (chordCross a b x y) := by
  unfold chordCross
  infer_instance

theorem chordCross_swap_left {V : Type*} [LinearOrder V] (a b x y : V) :
    chordCross b a x y ↔ chordCross a b x y := by
  simp only [chordCross, min_comm b a, max_comm b a]

theorem chordCross_swap_right {V : Type*} [LinearOrder V] (a b x y : V) :
    chordCross a b y x ↔ chordCross a b x y := by
  simp only [chordCross, min_comm y x, max_comm y x]

theorem chordCross_comm {V : Type*} [LinearOrder V] (a b x y : V) :
    chordCross x y a b ↔ chordCross a b x y := by
  exact or_comm

theorem chordCross_sorted {V : Type*} [LinearOrder V] {a b x y : V} (hab : a < b)
    (hxy : x < y) (hax : a < x) (hb : b ≠ x) (hby : b ≠ y) :
    (invBit a x + invBit a y + invBit b x + invBit b y) % 2 =
      if chordCross a b x y then 1 else 0 := by
  have hay := hax.trans hxy
  simp only [invBit, chordCross, min_eq_left hab.le, max_eq_right hab.le, min_eq_left hxy.le,
    max_eq_right hxy.le, hax, hay.not_gt, hax.not_gt, false_and, true_and, or_false, ite_false, zero_add]
  rcases lt_or_gt_of_ne hb with hb | hb
  · have hby := hb.trans hxy
    simp [hb.not_gt, hby.not_gt]
  · rcases lt_or_gt_of_ne hby with hy | hy
    · simp [hb, hy, hy.not_gt]
    · simp [hb, hy, hy.not_gt]

theorem chordCross_four_inversions_of_left {V : Type*} [LinearOrder V]
    {a b x y : V} (hab : a < b) (hxy : x < y) (hax : a ≠ x)
    (hbx : b ≠ x) (hby : b ≠ y) (hay : a ≠ y) :
    (invBit a x + invBit a y + invBit b x + invBit b y) % 2 =
      if chordCross a b x y then 1 else 0 := by
  rcases lt_or_gt_of_ne hax with h | h
  · exact chordCross_sorted hab hxy h hbx hby
  · have he := chordCross_sorted hxy hab h hay.symm hby.symm
    simp only [chordCross_comm a b x y] at he
    have hb {u v : V} (hne : u ≠ v) : invBit u v + invBit v u = 1 := by
      rcases lt_or_gt_of_ne hne with h | h <;> simp [invBit, h, h.not_gt]
    have h₁ := hb hax
    have h₂ := hb hay
    have h₃ := hb hbx
    have h₄ := hb hby
    omega

theorem chordCross_four_inversions {V : Type*} [LinearOrder V] {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hbx : b ≠ x)
    (hby : b ≠ y) (hay : a ≠ y) :
    (invBit a x + invBit a y + invBit b x + invBit b y) % 2 =
      if chordCross a b x y then 1 else 0 := by
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hxy with hy | hy
  · exact chordCross_four_inversions_of_left h hy hax hbx hby hay
  · have he := chordCross_four_inversions_of_left h hy hay hby hbx hax
    simp only [chordCross_swap_right a b x y] at he
    rwa [show invBit a y + invBit a x + invBit b y + invBit b x =
      invBit a x + invBit a y + invBit b x + invBit b y by omega] at he
  · have he := chordCross_four_inversions_of_left h hy hbx hax hay hby
    simp only [chordCross_swap_left a b x y] at he
    rwa [show invBit b x + invBit b y + invBit a x + invBit a y =
      invBit a x + invBit a y + invBit b x + invBit b y by omega] at he
  · have he := chordCross_four_inversions_of_left h hy hby hay hax hbx
    simp only [chordCross_swap_left a b y x, chordCross_swap_right a b x y] at he
    rwa [show invBit b y + invBit b x + invBit a y + invBit a x =
        invBit a x + invBit a y + invBit b x + invBit b y by omega] at he

end OddGrid

namespace OddGrid

open Finset Equiv

theorem inversionPairs_sum {U V : Type*} [LinearOrder U] [LinearOrder V] [Fintype U]
    (f : U → V) :
    (inversionPairs f).card = ∑ x : U, ∑ y : U, if x < y then invBit (f x) (f y) else 0 := by
  rw [inversionPairs, Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : x < y <;> simp [h, invBit]

theorem two_bit_congr {n m : ℕ} (h : n % 2 = m % 2) : (n : ZMod 2) = (m : ZMod 2) := by
  rw [← ZMod.natCast_mod n 2, ← ZMod.natCast_mod m 2, h]

theorem sum_pair_signature {I V : Type*} [LinearOrder I] [Fintype I] [LinearOrder V]
    (f : Lex (I × Bool) → V) (hf : Function.Injective f) :
    ((inversionPairs f).card : ZMod 2) =
      (∑ i : I, (invBit (f (toLex (i,false))) (f (toLex (i,true))) : ZMod 2)) +
      ∑ i : I, ∑ j : I, if i < j ∧
        chordCross (f (toLex (i,false))) (f (toLex (i,true)))
          (f (toLex (j,false))) (f (toLex (j,true))) then 1 else 0 := by
  classical
  rw [inversionPairs_sum]
  have hsum (u : Lex (I × Bool) → ℕ) :
      ∑ x, u x = ∑ i : I, ∑ b : Bool, u (toLex (i,b)) := by
    rw [← Equiv.sum_comp (toLex : I × Bool ≃ Lex (I × Bool)) u, Fintype.sum_prod_type]
  rw [hsum]
  simp_rw [hsum]
  have hsplit (i : I) :
      (∑ b : Bool, ∑ j : I, ∑ c : Bool,
        if toLex (i,b) < toLex (j,c) then invBit (f (toLex (i,b))) (f (toLex (j,c))) else 0)
        =
      ∑ j : I, ∑ b : Bool, ∑ c : Bool,
        if toLex (i,b) < toLex (j,c) then invBit (f (toLex (i,b))) (f (toLex (j,c))) else 0 :=
    Finset.sum_comm
  simp_rw [hsplit]
  push_cast
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let t : ZMod 2 := invBit (f (toLex (i,false))) (f (toLex (i,true)))
  have hd : (∑ j : I, if j = i then t else 0) = t := by simp
  change _ = t + _
  rw [← hd]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fintype.sum_bool, Prod.Lex.toLex_lt_toLex]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hn : i ≠ j := hij.ne
    simp only [hij, hn, true_or, ite_true, false_and, true_and]
    have hd (u v : Bool) : f (toLex (i,u)) ≠ f (toLex (j,v)) := by
      intro h
      exact hn (congrArg (fun p : Lex (I × Bool) => (ofLex p).1) (hf h))
    have hi (a : I) : f (toLex (a,false)) ≠ f (toLex (a,true)) := by
      intro h
      exact Bool.false_ne_true (congrArg (fun p : Lex (I × Bool) => (ofLex p).2) (hf h))
    have hc := chordCross_four_inversions (hi i) (hi j)
      (hd false false) (hd true false) (hd true true) (hd false true)
    let x : ℕ := if chordCross (f (toLex (i,false))) (f (toLex (i,true)))
      (f (toLex (j,false))) (f (toLex (j,true))) then 1 else 0
    have hmod : x % 2 = x := by unfold x; split_ifs <;> rfl
    have h := two_bit_congr (hc.trans hmod.symm)
    simp only [Nat.cast_add, x, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
    simpa only [ite_eq_right hn.symm, zero_add, add_assoc, add_left_comm, add_comm] using h
  · have hb : ¬true < false := by decide
    simp [t, hb]
  · have hn : i ≠ j := hji.ne'
    simp [hji.not_gt, hn, hn.symm]

end OddGrid

namespace OddGrid

def rowIndex (n r c : ℕ) := r * n + c

theorem rowIndex_lt_iff {n r s c d : ℕ} (hc : c < n) (hd : d < n) :
    rowIndex n r c < rowIndex n s d ↔ r < s ∨ r = s ∧ c < d := by
  have h {a b x y : ℕ} (hab : a < b) (hx : x < n) :
      rowIndex n a x < rowIndex n b y := by
    unfold rowIndex
    have hmul : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right _ hab
    rw [Nat.add_mul, one_mul] at hmul
    omega
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · exact iff_of_true (h hrs hc) (Or.inl hrs)
  · simp [rowIndex]
  · exact iff_of_false (h hsr hd).not_gt (by omega)

theorem rowIndex_injective {n r s c d : ℕ} (hc : c < n) (hd : d < n)
    (h : rowIndex n r c = rowIndex n s d) : r = s ∧ c = d := by
  have h₁ : ¬(r < s ∨ r = s ∧ c < d) := (rowIndex_lt_iff hc hd).not.mp (not_lt.mpr h.ge)
  have h₂ : ¬(s < r ∨ s = r ∧ d < c) := (rowIndex_lt_iff hd hc).not.mp (not_lt.mpr h.le)
  omega

theorem horizontal_chord_never_crosses {n r c a b : ℕ} :
    ¬ chordCross (rowIndex n r c) (rowIndex n r (c+1)) a b := by
  have h : rowIndex n r c ≤ rowIndex n r (c+1) := by simp [rowIndex]
  unfold chordCross
  rw [min_eq_left h, max_eq_right h]
  unfold rowIndex
  omega

theorem vertical_chord_cross_iff {n r s c d : ℕ}
    (hc : c < n) (hd : d < n) (hne : r = s → c ≠ d) :
    chordCross (rowIndex n r c) (rowIndex n (r+1) c)
      (rowIndex n s d) (rowIndex n (s+1) d) ↔
      r = s ∨ (r+1 = s ∧ d < c) ∨ (s+1 = r ∧ c < d) := by
  have h₁ : rowIndex n r c ≤ rowIndex n (r+1) c := (rowIndex_lt_iff hc hc).mpr (Or.inl (by omega)) |>.le
  have h₂ : rowIndex n s d ≤ rowIndex n (s+1) d := (rowIndex_lt_iff hd hd).mpr (Or.inl (by omega)) |>.le
  unfold chordCross
  rw [min_eq_left h₁, max_eq_right h₁, min_eq_left h₂, max_eq_right h₂]
  simp only [rowIndex_lt_iff hc hd, rowIndex_lt_iff hd hc]
  rcases lt_trichotomy r s with hl | he | hg
  · omega
  · have h := hne he
    omega
  · omega

end OddGrid

namespace OddGrid

open Finset

structure PositionedDomino (n : ℕ) where
  row : ℕ
  col : ℕ
  vertical : Bool
  row_bound : row + (if vertical then 1 else 0) < n
  col_bound : col + (if vertical then 0 else 1) < n

namespace PositionedDomino

variable {n : ℕ}

def endRow (e : PositionedDomino n) := e.row + if e.vertical then 1 else 0
def endCol (e : PositionedDomino n) := e.col + if e.vertical then 0 else 1
def start (e : PositionedDomino n) := rowIndex n e.row e.col
def finish (e : PositionedDomino n) := rowIndex n e.endRow e.endCol

theorem col_lt (e : PositionedDomino n) : e.col < n :=
  lt_of_le_of_lt (Nat.le_add_right ..) e.col_bound

theorem row_lt (e : PositionedDomino n) : e.row < n :=
  lt_of_le_of_lt (Nat.le_add_right ..) e.row_bound

theorem start_lt_finish (e : PositionedDomino n) : e.start < e.finish := by
  apply (rowIndex_lt_iff e.col_lt e.col_bound).mpr
  unfold endRow
  cases h : e.vertical <;> simp [h]

/-- Each crossing is assigned to the later endpoint of one vertical edge. -/
def crossesInto (e f : PositionedDomino n) : Prop :=
  e.vertical = true ∧ f.vertical = true ∧ f.col < e.col ∧
    (f.row = e.endRow ∨ f.endRow = e.endRow)

instance (e f : PositionedDomino n) : Decidable (e.crossesInto f) := by
  unfold crossesInto
  infer_instance

theorem crossesInto_asymm {e f : PositionedDomino n} :
    e.crossesInto f → ¬ f.crossesInto e :=
  fun h h' => Nat.lt_asymm h.2.2.1 h'.2.2.1

theorem crossesInto_self (e : PositionedDomino n) : ¬ e.crossesInto e := by simp [crossesInto]

theorem chordCross_iff_oriented (e f : PositionedDomino n) (hstart : e.start ≠ f.start) :
    chordCross e.start e.finish f.start f.finish ↔ e.crossesInto f ∨ f.crossesInto e := by
  have hne : e.row = f.row → e.col ≠ f.col := by
    intro hr hc
    apply hstart
    simp [start, hr, hc]
  by_cases he : e.vertical = true <;> by_cases hf : f.vertical = true
  · have hh := vertical_chord_cross_iff e.col_lt f.col_lt hne
    simp only [start, finish, endRow, endCol, crossesInto, he, hf, ite_true, add_zero,
      true_and] at *
    rw [hh]
    by_cases h : e.row = f.row
    · have hcol := hne h
      omega
    · omega
  · have hf' : f.vertical = false := Bool.eq_false_iff.mpr hf
    rw [← chordCross_comm]
    simp only [crossesInto, hf]
    simpa [start, finish, endRow, endCol, hf', he] using
      (horizontal_chord_never_crosses (n := n) (r := f.row) (c := f.col)
        (a := e.start) (b := e.finish))
  · have he' : e.vertical = false := Bool.eq_false_iff.mpr he
    simp only [crossesInto, he]
    simpa [start, finish, endRow, endCol, he', hf] using
      (horizontal_chord_never_crosses (n := n) (r := e.row) (c := e.col)
        (a := f.start) (b := f.finish))
  · have he' : e.vertical = false := Bool.eq_false_iff.mpr he
    simp only [crossesInto, he, hf]
    simpa [start, finish, endRow, endCol, he', hf] using
      (horizontal_chord_never_crosses (n := n) (r := e.row) (c := e.col)
        (a := f.start) (b := f.finish))

def inRowPrefix (r c x y : ℕ) : ℕ := if x = r ∧ y < c then 1 else 0

theorem vertical_prefix_parity (e f : PositionedDomino n) (he : e.vertical = true)
    (hdisjoint : e = f ∨ (e.finish ≠ f.start ∧ e.finish ≠ f.finish)) :
    (if e.crossesInto f then (1 : ZMod 2) else 0) =
      (inRowPrefix e.endRow e.col f.row f.col : ZMod 2) +
        (inRowPrefix e.endRow e.col f.endRow f.endCol : ZMod 2) := by
  by_cases hv : f.vertical = true
  · unfold crossesInto inRowPrefix
    simp only [endCol, he, hv, ite_true, true_and, add_zero, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    have hh : f.endRow = f.row + 1 := by simp [endRow, hv]
    split_ifs <;> first | rfl | omega
  · have hh : f.vertical = false := Bool.eq_false_iff.mpr hv
    have hrow : f.endRow = f.row := by simp [endRow, hh]
    have hcol : f.endCol = f.col+1 := by simp [endCol, hh]
    have hn : ¬(f.row = e.endRow ∧ f.col + 1 = e.col) := by
      rintro ⟨hr, hc⟩
      rcases hdisjoint with rfl | hd
      · simp [he] at hh
      · apply hd.2
        simp [finish, hr, hrow, hc, endCol, he, hh]
    have hp : (f.row = e.endRow ∧ f.col < e.col) ↔
        (f.row = e.endRow ∧ f.col + 1 < e.col) := by omega
    have hc : ¬e.crossesInto f := fun h => hv h.2.1
    rw [ite_eq_right hc]
    simp only [inRowPrefix, hrow, hcol, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases h : f.row = e.endRow ∧ f.col < e.col
    · rw [ite_eq_left h, ite_eq_left (hp.mp h)]
      decide
    · rw [ite_eq_right h, ite_eq_right (fun hp' => h (hp.mpr hp')), add_zero]

end PositionedDomino

end OddGrid

namespace OddGrid

open Finset
open PositionedDomino

variable {I : Type*} [LinearOrder I] [Fintype I] {n : ℕ}

def orientedCrossBit (e f : PositionedDomino n) : ZMod 2 := if e.crossesInto f then 1 else 0

theorem grid_crossing_sum (e : I → PositionedDomino n)
    (he : Function.Injective (fun i => (e i).start)) :
    (∑ i : I, ∑ j : I, if i < j ∧
      chordCross (e i).start (e i).finish (e j).start (e j).finish then (1 : ZMod 2) else 0) =
      ∑ i : I, ∑ j : I, orientedCrossBit (e i) (e j) := by
  classical
  let f : I → I → ZMod 2 := fun i j => orientedCrossBit (e i) (e j)
  have hf (i : I) : f i i = 0 := by simp [f, orientedCrossBit, crossesInto_self]
  have hs : (∑ i : I, ∑ j : I, if i < j then f j i else 0) =
      ∑ i : I, ∑ j : I, if j < i then f i j else 0 := Finset.sum_comm
  calc
    _ = ∑ i : I, ∑ j : I, if i < j then f i j + f j i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · have hch := chordCross_iff_oriented (e i) (e j) (he.ne hij.ne)
        simp only [hij, true_and, hch, ite_true, f, orientedCrossBit]
        by_cases h₁ : (e i).crossesInto (e j)
        · simp [h₁, crossesInto_asymm h₁]
        · simp [h₁]
      · simp [hij]
    _ = (∑ i : I, ∑ j : I, if i < j then f i j else 0) +
        ∑ i : I, ∑ j : I, if i < j then f j i else 0 := by
      simp_rw [ite_add_zero, Finset.sum_add_distrib]
    _ = _ := by
      rw [hs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change (if i < j then f i j else 0) + (if j < i then f i j else 0) = f i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.not_gt]
      · simp [hf]
      · simp [hji, hji.not_gt]

theorem sum_punctured_prefix (h : Fin n × Fin n) (r : Fin n) (c : ℕ) (hc : c ≤ n) :
    (∑ b : {b : Fin n × Fin n // b ≠ h},
      (inRowPrefix r.val c b.val.1.val b.val.2.val : ZMod 2)) =
      (c : ZMod 2) + (inRowPrefix r.val c h.1.val h.2.val : ZMod 2) := by
  classical
  let F : Fin n × Fin n → ZMod 2 := fun b => inRowPrefix r.val c b.1.val b.2.val
  have hcard : (Finset.univ.filter (fun x : Fin n => x.val < c)).card = c := by
    let p : Fin c ↪ Fin n := ⟨fun x => Fin.castLE hc x, fun _ _ he => Fin.ext (congrArg (Fin.val : Fin n → ℕ) he)⟩
    have hmap : Finset.univ.map p = Finset.univ.filter (fun x : Fin n => x.val < c) := by
      ext x
      simp only [mem_map, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isLt, fun hlt => ⟨⟨x.val,hlt⟩, Fin.ext rfl⟩⟩
    rw [← hmap, Finset.card_map]
    simp
  have hfull : (∑ b : Fin n × Fin n, F b) = (c : ZMod 2) := by
    rw [Fintype.sum_prod_type]
    rw [show (∑ x : Fin n, ∑ y : Fin n, F (x,y)) =
        ∑ x : Fin n, if x = r then (∑ y : Fin n, if y.val < c then (1 : ZMod 2) else 0) else 0 by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = r
      · subst x
        simp [F, inRowPrefix, Nat.cast_ite]
      · have hn : x.val ≠ r.val := fun he => h (Fin.ext he)
        simp [F, inRowPrefix, h, hn]]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ r), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  have hp : (∑ b : {b : Fin n × Fin n // b ≠ h}, F b.val) =
      ∑ b ∈ Finset.univ.erase h, F b := by
    symm
    apply Finset.sum_subtype
    simp
  have hpart := Finset.sum_erase_add Finset.univ F (Finset.mem_univ h)
  rw [← hp, hfull] at hpart
  change _ = (c : ZMod 2) + F h
  have hz : F h + F h = 0 := by
    rw [← two_mul]
    change ((2 : ℕ) : ZMod 2) * F h = 0
    rw [ZMod.natCast_self, zero_mul]
  rw [← hpart, add_assoc, hz, add_zero]

end OddGrid
