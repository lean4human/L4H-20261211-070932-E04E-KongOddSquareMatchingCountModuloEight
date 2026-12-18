import OddGridAxialMatrix

namespace OddGrid

variable {B W : Type*}

def bipartiteAdj (r : B → W → Prop) : B ⊕ W → B ⊕ W → Prop
  | .inl b, .inr w => r b w
  | .inr w, .inl b => r b w
  | _, _ => False

def bipartiteGraph (r : B → W → Prop) : SimpleGraph (B ⊕ W) where
  Adj := bipartiteAdj r
  symm.symm := by intro x y h; cases x <;> cases y <;> exact h
  loopless.irrefl := by intro x; cases x <;> exact not_false

def SupportedBijection (r : B → W → Prop) := {f : W ≃ B // ∀ w, r (f w) w}

noncomputable def matchingMate {G : SimpleGraph (B ⊕ W)} {M : G.Subgraph}
    (hm : M.IsPerfectMatching) (x : B ⊕ W) : B ⊕ W :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm x).choose

theorem matchingMate_adj {G : SimpleGraph (B ⊕ W)} {M : G.Subgraph}
    (hm : M.IsPerfectMatching) (x : B ⊕ W) : M.Adj x (matchingMate hm x) :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm x).choose_spec.1

theorem matchingMate_unique {G : SimpleGraph (B ⊕ W)} {M : G.Subgraph}
    (hm : M.IsPerfectMatching) {x y : B ⊕ W} (hy : M.Adj x y) : y = matchingMate hm x :=
  (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm x).choose_spec.2 y hy

theorem matchingMate_involutive {G : SimpleGraph (B ⊕ W)} {M : G.Subgraph}
    (hm : M.IsPerfectMatching) : Function.Involutive (matchingMate hm) :=
  fun x => (matchingMate_unique hm ((matchingMate_adj hm x).symm)).symm

theorem whiteMate_exists {r : B → W → Prop}
    (M : {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching}) (w : W) :
    ∃ b : B, matchingMate M.property (.inr w) = .inl b := by
  have had := M.val.adj_sub (matchingMate_adj M.property (.inr w))
  cases h : matchingMate M.property (.inr w) with
  | inl b => exact ⟨b, rfl⟩
  | inr w' => rw [h] at had; exact False.elim had

noncomputable def bijectionOfMatching {r : B → W → Prop}
    (M : {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching}) : SupportedBijection r := by
  let hb := whiteMate_exists M
  have hw (b : B) : ∃ w : W, matchingMate M.property (.inl b) = .inr w := by
    have had := M.val.adj_sub (matchingMate_adj M.property (.inl b))
    cases h : matchingMate M.property (.inl b) with
    | inl b' => rw [h] at had; exact False.elim had
    | inr w => exact ⟨w, rfl⟩
  refine ⟨⟨(fun w => (hb w).choose), (fun b => (hw b).choose), ?_, ?_⟩, ?_⟩
  · intro w
    have h := matchingMate_involutive M.property (.inr w)
    rw [(hb w).choose_spec, (hw _).choose_spec] at h
    exact Sum.inr.inj h
  · intro b
    have h := matchingMate_involutive M.property (.inl b)
    rw [(hw b).choose_spec, (hb _).choose_spec] at h
    exact Sum.inl.inj h
  · intro w
    have h := M.val.adj_sub (matchingMate_adj M.property (.inr w))
    rw [(hb w).choose_spec] at h
    exact h

def matchingOfBijection {r : B → W → Prop} (f : SupportedBijection r) :
    {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} := by
  let g : SimpleGraph (B ⊕ W) := bipartiteGraph fun b w => f.val w = b
  have hg : g ≤ bipartiteGraph r := by
    intro x y h
    cases x with
    | inl b =>
      cases y with
      | inl => exact False.elim h
      | inr w =>
        change f.val w = b at h
        exact h ▸ f.property w
    | inr w =>
      cases y with
      | inl b =>
        change f.val w = b at h
        exact h ▸ f.property w
      | inr => exact False.elim h
  refine ⟨(bipartiteGraph r).toSubgraph g hg, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_⟩
  intro x
  cases x with
  | inl b =>
    refine ⟨.inr (f.val.symm b), f.val.apply_symm_apply b, ?_⟩
    intro y hy
    cases y with
    | inl => exact False.elim hy
    | inr w =>
      apply congrArg Sum.inr
      apply f.val.injective
      exact hy.trans (f.val.apply_symm_apply b).symm
  | inr w =>
    refine ⟨.inl (f.val w), rfl, ?_⟩
    intro y hy
    cases y with
    | inl b =>
      change f.val w = b at hy
      exact congrArg Sum.inl hy.symm
    | inr => exact False.elim hy

theorem bijection_matching_adjacency {r : B → W → Prop}
    (M : {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching}) (w : W) :
    M.val.Adj (.inr w) (.inl ((bijectionOfMatching M).val w)) := by
  change M.val.Adj (.inr w) (.inl (whiteMate_exists M w).choose)
  rw [← (whiteMate_exists M w).choose_spec]
  exact matchingMate_adj M.property (.inr w)

noncomputable def perfectMatchingEquivSupportedBijection (r : B → W → Prop) :
    {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} ≃ SupportedBijection r where
  toFun := bijectionOfMatching
  invFun := matchingOfBijection
  left_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact (Set.eq_univ_of_forall (fun v => (matchingOfBijection (bijectionOfMatching M)).property.2 v)).trans
        (Set.eq_univ_of_forall (fun v => M.property.2 v)).symm
    · funext x y
      apply propext
      cases x with
      | inr w =>
        cases y with
        | inr w' =>
          exact ⟨False.elim, fun h => False.elim (M.val.adj_sub h)⟩
        | inl b =>
          change (bijectionOfMatching M).val w = b ↔ M.val.Adj (.inr w) (.inl b)
          constructor
          · rintro rfl
            exact bijection_matching_adjacency M w
          · intro h
            exact (Sum.inl.inj ((matchingMate_unique M.property (bijection_matching_adjacency M w)).trans
              (matchingMate_unique M.property h).symm))
      | inl b =>
        cases y with
        | inl b' =>
          exact ⟨False.elim, fun h => False.elim (M.val.adj_sub h)⟩
        | inr w =>
          change (bijectionOfMatching M).val w = b ↔ M.val.Adj (.inl b) (.inr w)
          constructor
          · rintro rfl
            exact (bijection_matching_adjacency M w).symm
          · intro h
            exact (Sum.inl.inj ((matchingMate_unique M.property (bijection_matching_adjacency M w)).trans
              (matchingMate_unique M.property h.symm).symm))
  right_inv f := by
    apply Subtype.ext
    apply Equiv.ext
    intro w
    have h := bijection_matching_adjacency (matchingOfBijection f) w
    change f.val w = (bijectionOfMatching (matchingOfBijection f)).val w at h
    exact h.symm

end OddGrid

namespace OddGrid

open Matrix Finset

variable {W B : Type*} [Fintype W] [DecidableEq W]

noncomputable def supportedPermEquiv (r : B → W → Prop) (e : W ≃ B) :
    {p : Equiv.Perm W // ∀ w, r (e (p w)) w} ≃ SupportedBijection r where
  toFun p := ⟨p.val.trans e, p.property⟩
  invFun f := ⟨f.val.trans e.symm, fun w => by simpa using f.property w⟩
  left_inv p := by apply Subtype.ext; ext w; simp
  right_inv f := by apply Subtype.ext; ext w; simp

/-- A signing with a uniform nonzero determinant term on supported permutations
counts perfect matchings up to its overall sign. -/
theorem natAbs_det_eq_matching_count (r : B → W → Prop) (e : W ≃ B)
    (A : Matrix W W ℤ) (s : ℤ) (hs : s.natAbs = 1)
    (hz : ∀ a b, ¬r (e a) b → A a b = 0)
    (hterm : ∀ p : Equiv.Perm W, (∀ w, r (e (p w)) w) →
      ((Equiv.Perm.sign p : ℤˣ) : ℤ) * (∏ w, A (p w) w) = s) :
    A.det.natAbs = Nat.card {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} := by
  classical
  let q : Equiv.Perm W → Prop := fun p => ∀ w, r (e (p w)) w
  have hc := Nat.card_congr ((supportedPermEquiv r e).trans
    (perfectMatchingEquivSupportedBijection r).symm)
  rw [← hc]
  have he (p : Equiv.Perm W) : ((Equiv.Perm.sign p : ℤˣ) : ℤ) * (∏ w, A (p w) w) =
      if q p then s else 0 := by
    by_cases hp : q p
    · rw [ite_eq_left hp]
      exact hterm p hp
    · rw [ite_eq_right hp]
      obtain ⟨w, hw⟩ : ∃ w, ¬r (e (p w)) w := not_forall.mp hp
      have hzero : (∏ j, A (p j) j) = 0 :=
        Finset.prod_eq_zero (f := fun j => A (p j) j) (Finset.mem_univ w) (hz (p w) w hw)
      rw [hzero, mul_zero]
  have hdet : A.det = (Nat.card {p : Equiv.Perm W // q p} : ℤ) * s := by
    rw [Matrix.det_apply']
    calc
      _ = ∑ p : Equiv.Perm W, if q p then s else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        simpa only [Int.cast_id] using he p
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
  rw [hdet, Int.natAbs_mul, hs, Int.natAbs_natCast, mul_one]

end OddGrid

namespace OddGrid

variable {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}

def pullMatching (e : G ≃g H) (M : {M : H.Subgraph // M.IsPerfectMatching}) :
    {M : G.Subgraph // M.IsPerfectMatching} := by
  let N : G.Subgraph :=
    { verts := {u | e u ∈ M.val.verts}
      Adj := fun u w => M.val.Adj (e u) (e w)
      adj_sub := fun h => e.map_rel_iff.mp (M.val.adj_sub h)
      edge_vert := fun h => M.val.edge_vert h
      symm.symm := fun _ _ h => h.symm }
  refine ⟨N, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr (fun u => ?_)⟩
  obtain ⟨v, hv, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp M.property (e u)
  refine ⟨e.symm v, ?_, ?_⟩
  · change M.val.Adj (e u) (e (e.symm v))
    simpa using hv
  · intro w hw
    change M.val.Adj (e u) (e w) at hw
    apply e.injective
    simpa using hu (e w) hw

def perfectMatchingIso (e : G ≃g H) :
    {M : G.Subgraph // M.IsPerfectMatching} ≃ {M : H.Subgraph // M.IsPerfectMatching} where
  toFun := pullMatching e.symm
  invFun := pullMatching e
  left_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · ext u
      change e.symm (e u) ∈ M.val.verts ↔ u ∈ M.val.verts
      simp
    · funext u v
      change M.val.Adj (e.symm (e u)) (e.symm (e v)) = M.val.Adj u v
      simp
  right_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · ext u
      change e (e.symm u) ∈ M.val.verts ↔ u ∈ M.val.verts
      simp
    · funext u v
      change M.val.Adj (e (e.symm u)) (e (e.symm v)) = M.val.Adj u v
      simp

def squareGrid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  (SimpleGraph.pathGraph n).boxProd (SimpleGraph.pathGraph n)

def puncturedGrid {n : ℕ} (h : Fin n × Fin n) : SimpleGraph {b : Fin n × Fin n // b ≠ h} :=
  (squareGrid n).induce {b | b ≠ h}

abbrev BlackPunctured {n : ℕ} (h : Fin n × Fin n) :=
  {b : Fin n × Fin n // ¬White b ∧ b ≠ h}

abbrev WhiteCells (n : ℕ) := {b : Fin n × Fin n // White b}

def colorsEquiv {n : ℕ} (h : Fin n × Fin n) (hh : ¬White h) :
    {b : Fin n × Fin n // b ≠ h} ≃ BlackPunctured h ⊕ WhiteCells n where
  toFun b := if hb : White b.val then .inr ⟨b.val,hb⟩ else .inl ⟨b.val,hb,b.property⟩
  invFun
    | .inl b => ⟨b.val,b.property.2⟩
    | .inr b => ⟨b.val, fun he => hh (he ▸ b.property)⟩
  left_inv b := by
    dsimp
    split_ifs <;> exact Subtype.ext rfl
  right_inv b := by
    cases b with
    | inl b => exact dite_eq_right b.property.1
    | inr b => exact dite_eq_left b.property

theorem squareGrid_color {n : ℕ} {a b : Fin n × Fin n}
    (hab : (squareGrid n).Adj a b) : White a ↔ ¬ White b := by
  simp only [squareGrid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj] at hab
  unfold White
  rcases hab with ⟨hs, he⟩ | ⟨hs, he⟩
  · have hval := congrArg Fin.val he
    rcases hs with h | h <;> omega
  · have hval := congrArg Fin.val he
    rcases hs with h | h <;> omega

def puncturedRelation {n : ℕ} {h : Fin n × Fin n} (b : BlackPunctured h) (w : WhiteCells n) : Prop :=
  (squareGrid n).Adj b.val w.val

def puncturedGridIso {n : ℕ} (h : Fin n × Fin n) (hh : ¬White h) :
    puncturedGrid h ≃g bipartiteGraph (@puncturedRelation n h) where
  toEquiv := colorsEquiv h hh
  map_rel_iff' {a b} := by
    change bipartiteAdj (@puncturedRelation n h) ((colorsEquiv h hh) a) ((colorsEquiv h hh) b) ↔
      (squareGrid n).Adj a.val b.val
    by_cases ha : White a.val <;> by_cases hb : White b.val
    · change bipartiteAdj _ (if hc : White a.val then _ else _) (if hd : White b.val then _ else _) ↔ _
      rw [dite_eq_left ha, dite_eq_left hb]
      exact ⟨False.elim, fun he => (squareGrid_color he).mp ha hb⟩
    · change bipartiteAdj _ (if hc : White a.val then _ else _) (if hd : White b.val then _ else _) ↔ _
      rw [dite_eq_left ha, dite_eq_right hb]
      exact SimpleGraph.adj_comm _ _ _
    · change bipartiteAdj _ (if hc : White a.val then _ else _) (if hd : White b.val then _ else _) ↔ _
      rw [dite_eq_right ha, dite_eq_left hb]
      rfl
    · change bipartiteAdj _ (if hc : White a.val then _ else _) (if hd : White b.val then _ else _) ↔ _
      rw [dite_eq_right ha, dite_eq_right hb]
      exact ⟨False.elim, fun he => ha ((squareGrid_color he).mpr hb)⟩

end OddGrid

namespace OddGrid

def squareGridSwap (n : ℕ) : squareGrid n ≃g squareGrid n where
  toEquiv := Equiv.prodComm _ _
  map_rel_iff' := by simp [squareGrid, or_comm]

theorem pathGraph_reverse {n : ℕ} (a b : Fin n) :
    (SimpleGraph.pathGraph n).Adj a.rev b.rev ↔ (SimpleGraph.pathGraph n).Adj a b := by
  simp only [SimpleGraph.pathGraph_adj, Fin.val_rev]
  have := a.isLt
  have := b.isLt
  omega

def squareGridMirror (n : ℕ) : squareGrid n ≃g squareGrid n where
  toEquiv := (Equiv.refl _).prodCongr Fin.revPerm
  map_rel_iff' {a b} := by
    change (squareGrid n).Adj (a.1, a.2.rev) (b.1, b.2.rev) ↔ (squareGrid n).Adj a b
    simp only [squareGrid, SimpleGraph.boxProd_adj, Fin.rev_inj, pathGraph_reverse]

def moveHole {n : ℕ} (e : squareGrid n ≃g squareGrid n) (h : Fin n × Fin n) :
    puncturedGrid h ≃g puncturedGrid (e h) where
  toEquiv :=
    { toFun := fun b => ⟨e b.val, fun he => b.property (e.injective he)⟩
      invFun := fun b => ⟨e.symm b.val, fun he => b.property ((e.apply_symm_apply b.val).symm.trans (congrArg e he))⟩
      left_inv := fun b => Subtype.ext (e.symm_apply_apply b.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val) }
  map_rel_iff' := e.map_rel_iff

theorem swap_white {n : ℕ} (x : Fin n × Fin n) : White (squareGridSwap n x) ↔ White x := by
  change x.2.val % 2 ≠ x.1.val % 2 ↔ x.1.val % 2 ≠ x.2.val % 2
  exact ne_comm

theorem odd_mirror_white (k : ℕ) (x : Fin (2*k+1) × Fin (2*k+1)) :
    White (squareGridMirror (2*k+1) x) ↔ White x := by
  change x.1.val % 2 ≠ x.2.rev.val % 2 ↔ x.1.val % 2 ≠ x.2.val % 2
  rw [Fin.val_rev]
  have := x.2.isLt
  omega

noncomputable def gridMatchingCount {n : ℕ} (h : Fin n × Fin n) :=
  Nat.card {M : (puncturedGrid h).Subgraph // M.IsPerfectMatching}

theorem gridMatchingCount_move {n : ℕ} (e : squareGrid n ≃g squareGrid n)
    (h : Fin n × Fin n) : gridMatchingCount h = gridMatchingCount (e h) :=
  Nat.card_congr (perfectMatchingIso (moveHole e h))

/-- Every admissible axial hole other than the center can be moved east by
interchanging the coordinates and reversing the second coordinate. -/
theorem axial_of_east (k : ℕ) (q : ℕ → Prop)
    (he : ∀ h : Fin (2*k+1) × Fin (2*k+1),
      h.1.val = k → k + 2 ≤ h.2.val → ¬White h → q (gridMatchingCount h))
    (h : Fin (2*k+1) × Fin (2*k+1))
    (hax : h.1.val = k ∨ h.2.val = k)
    (hnc : ¬(h.1.val = k ∧ h.2.val = k)) (hb : ¬White h) : q (gridMatchingCount h) := by
  have row (a : Fin (2*k+1) × Fin (2*k+1))
      (hrow : a.1.val = k) (hcol : a.2.val ≠ k) (ha : ¬White a) : q (gridMatchingCount a) := by
    have hpar : a.1.val % 2 = a.2.val % 2 := by simpa [White] using ha
    by_cases hright : k < a.2.val
    · exact he a hrow (by omega) ha
    · let b := squareGridMirror (2*k+1) a
      have hr : b.1.val = k := hrow
      have hc : k+2 ≤ b.2.val := by
        change k+2 ≤ a.2.rev.val
        rw [Fin.val_rev]
        have := a.2.isLt
        omega
      have hw : ¬White b := fun hw => ha ((odd_mirror_white k a).mp hw)
      rw [gridMatchingCount_move (squareGridMirror (2*k+1)) a]
      exact he b hr hc hw
  rcases hax with ha | ha
  · exact row h ha (fun hw => hnc ⟨ha, hw⟩) hb
  · rw [gridMatchingCount_move (squareGridSwap (2*k+1)) h]
    exact row ((squareGridSwap (2*k+1)) h) ha (fun hw => hnc ⟨hw, ha⟩)
      (fun hw => hb ((swap_white h).mp hw))

end OddGrid

namespace OddGrid

open Matrix Finset

noncomputable def repairedMatrix {k : ℕ} {h : Fin (2*k+1) × Fin (2*k+1)}
    (e : WhiteCells (2*k+1) ≃ BlackPunctured h) :
    Matrix (WhiteCells (2*k+1)) (WhiteCells (2*k+1)) ℤ :=
  Matrix.of (fun i b => repairedGrid k h.2.val (e i).val b.val)

theorem repairedGrid_zero {n k c : ℕ} (a b : Fin n × Fin n)
    (h : ¬(squareGrid n).Adj a b) : repairedGrid k c a b = 0 := by
  simp only [squareGrid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, not_or, not_and] at h
  have hzero : signedGrid ℤ n verticalSign a b = 0 := by
    unfold signedGrid
    by_cases hrow : a.1 = b.1 <;> by_cases hcol : a.2 = b.2
    · simp [hrow, hcol, pathMatrix]
    · have hh : ¬(b.2.val+1=a.2.val ∨ a.2.val+1=b.2.val) := fun hv => h.2 hv.symm hrow
      simp [hrow, hcol, pathMatrix, hh]
    · have hv : ¬(a.1.val+1=b.1.val ∨ b.1.val+1=a.1.val) := fun hv => h.1 hv hcol
      simp [hrow, hcol, pathMatrix, hv]
    · simp [hrow, hcol]
  unfold repairedGrid
  split_ifs <;> simp [hzero]

def axial_uniform_sign : Prop :=
  ∀ (k : ℕ) (h : Fin (2*k+1) × Fin (2*k+1)),
    h.1.val = k → k + 2 ≤ h.2.val → ¬White h →
    ∀ e : WhiteCells (2*k+1) ≃ BlackPunctured h,
      ∃ s : ℤ, s.natAbs = 1 ∧ ∀ p : Equiv.Perm (WhiteCells (2*k+1)),
        (∀ w, puncturedRelation (e (p w)) w) →
        ((Equiv.Perm.sign p : ℤˣ) : ℤ) * (∏ w, repairedMatrix e (p w) w) = s

theorem east_axial_count_of_sign (hsign : axial_uniform_sign)
    (k : ℕ) (h : Fin (2*k+1) × Fin (2*k+1))
    (hrow : h.1.val = k) (hc : k + 2 ≤ h.2.val) (hh : ¬White h) :
    (2 : ℕ)^(k + 1) ∣ gridMatchingCount h := by
  classical
  let r := @puncturedRelation (2*k+1) h
  have hcard : gridMatchingCount h = Nat.card {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
    Nat.card_congr (perfectMatchingIso (puncturedGridIso h hh))
  rw [hcard]
  by_cases he : Nonempty {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching}
  · obtain ⟨M⟩ := he
    let e := (bijectionOfMatching M).val
    let A := repairedMatrix e
    obtain ⟨s, hs, hp⟩ := hsign k h hrow hc hh e
    have hz (a b : WhiteCells (2*k+1)) (hn : ¬r (e a) b) : A a b = 0 :=
      repairedGrid_zero _ _ hn
    rw [← natAbs_det_eq_matching_count r e A s hs hz hp]
    have hk : 0 < k := by have := h.2.isLt; omega
    have hd : (2 : ℤ)^(k + 1) ∣ A.det := repaired_axial_det k h.2.val hk hc (fun i => (e i).val)
    have hd' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow] at hd'
    exact hd'
  · have : IsEmpty {M : (bipartiteGraph r).Subgraph // M.IsPerfectMatching} :=
      not_nonempty_iff.mp he
    simp

theorem axial_count_of_sign (hsign : axial_uniform_sign)
    (k : ℕ) (h : Fin (2*k+1) × Fin (2*k+1))
    (hax : h.1.val = k ∨ h.2.val = k)
    (hnc : ¬(h.1.val = k ∧ h.2.val = k)) (hb : h.1.val % 2 = h.2.val % 2) :
    (2 : ℕ)^(k+1) ∣ gridMatchingCount h :=
  axial_of_east k (fun a => (2 : ℕ)^(k+1) ∣ a) (east_axial_count_of_sign hsign k)
    h hax hnc (not_not_intro hb)

end OddGrid

namespace OddGrid

open Matrix

theorem repairedGrid_symm {n : ℕ} (k c : ℕ) (a b : Fin n × Fin n) :
    repairedGrid k c a b = repairedGrid k c b a := by
  have hr : axialRay k c a b ↔ axialRay k c b a := by
    constructor <;> intro h <;> rcases h with ⟨ha, hu, he⟩ <;>
      exact ⟨ha.symm, (show _ by rw [← ha]; exact hu), he.symm⟩
  have hs : signedGrid ℤ n verticalSign a b = signedGrid ℤ n verticalSign b a := by
    unfold signedGrid
    by_cases h : a.2 = b.2
    · simp [h, pathMatrix, or_comm, eq_comm]
    · simp [h, Ne.symm h, pathMatrix, or_comm, eq_comm]
  simp [repairedGrid, hr, hs]

theorem repairedGrid_horizontal {n k c : ℕ}
    (i j : Fin n) (hj : j.val+1<n) :
    repairedGrid k c (i,j) (i,⟨j.val+1,hj⟩) = 1 := by
  have h : j ≠ (⟨j.val+1,hj⟩ : Fin n) := by
    intro e
    have he := congrArg Fin.val e
    change j.val = j.val+1 at he
    omega
  have hn : ¬ axialRay k c (i,j) (i,(⟨j.val+1,hj⟩ : Fin n)) := fun e => h e.1
  simp [repairedGrid, hn, signedGrid, h, pathMatrix]

theorem repairedGrid_vertical {n k c : ℕ}
    (i j : Fin n) (hi : i.val+1<n) :
    repairedGrid k c (i,j) (⟨i.val+1,hi⟩,j) =
      if i.val+1=k ∧ c<j.val then -verticalSign j else verticalSign j := by
  have h : i ≠ (⟨i.val+1,hi⟩ : Fin n) := by
    intro e
    have he := congrArg Fin.val e
    change i.val = i.val+1 at he
    omega
  have hr : axialRay k c (i,j) ((⟨i.val+1,hi⟩ : Fin n),j) ↔ i.val+1=k ∧ c<j.val := by
    unfold axialRay
    simp only [true_and]
    omega
  simp [repairedGrid, hr, signedGrid, h, pathMatrix]

end OddGrid
